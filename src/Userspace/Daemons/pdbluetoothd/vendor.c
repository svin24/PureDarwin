// vendor.c - what a controller needs before the host resets it: its firmware, by vendor
// Copyright (c) 2026 The PureDarwin Project, SPDX-License-Identifier: MPL-2.0 OR BSD-2-Clause
//
// Intel Bluetooth USB secure-boot firmware download follows the Intel HCI vendor bootloader
// protocol as implemented in FreeBSD's iwmbtfw(8) (BSD-2-Clause).

#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#include "pdbt.h"

#define INTEL_USB_VENDOR          0x8087
#define INTEL_FW_DIR              "/Library/Firmware/intel"
#define INTEL_FW_MAX_SIZE         (4 * 1024 * 1024)

#define INTEL_HCI_RESET           0xfc01
#define INTEL_HCI_READ_VERSION    0xfc05
#define INTEL_HCI_SECURE_SEND     0xfc09
#define INTEL_HCI_READ_BOOT_PARAM 0xfc0d
#define INTEL_HCI_BOOT_PARAM_CMD  0xfc0e
#define INTEL_HCI_SET_EVENT_MASK  0xfc52
#define INTEL_HCI_WRITE_DDC       0xfc8b

#define INTEL_EVT_BOOTUP          0x02
#define INTEL_EVT_SECURE_RESULT   0x06

#define INTEL_RSA_HEADER_LEN      644
#define INTEL_ECDSA_HEADER_LEN    320
#define INTEL_CSS_VERSION_OFFSET  8
#define INTEL_CSS_VERSION_RSA     0x00010000u
#define INTEL_CSS_VERSION_ECDSA   0x00020000u

#define INTEL_FW_BOOTLOADER       0x06
#define INTEL_FW_OPERATIONAL      0x23
#define INTEL_TLV_BOOTLOADER      0x01
#define INTEL_TLV_OPERATIONAL     0x03

enum {
	INTEL_TLV_CNVI_TOP    = 0x10,
	INTEL_TLV_CNVR_TOP    = 0x11,
	INTEL_TLV_CNVI_BT     = 0x12,
	INTEL_TLV_IMAGE_TYPE  = 0x1c,
	INTEL_TLV_LIMITED_CCE = 0x2e,
	INTEL_TLV_SBE_TYPE    = 0x2f,
};

struct intel_tlv_version {
	uint32_t cnvi_top;
	uint32_t cnvr_top;
	uint32_t cnvi_bt;
	uint8_t img_type;
	uint8_t limited_cce;
	uint8_t sbe_type;
};

static bool intel_dl_done;
static uint8_t intel_dl_status;

static uint16_t
le16(const uint8_t *p)
{
	return (uint16_t)(p[0] | (p[1] << 8));
}

static uint32_t
le32(const uint8_t *p)
{
	return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static uint16_t
pack_cnvx_top(uint32_t v)
{
	return (uint16_t)(((v & 0x0f000000u) >> 16) | ((v & 0x0000000fu) << 12) | ((v & 0x00000ff0u) >> 4));
}

static int
read_file(const char *path, uint8_t **out_buf, size_t *out_len)
{
	int fd = open(path, O_RDONLY);
	if (fd < 0)
		return -errno;
	struct stat st;
	if (fstat(fd, &st) != 0) {
		int err = -errno;
		close(fd);
		return err;
	}
	if (st.st_size <= 0 || st.st_size > INTEL_FW_MAX_SIZE) {
		close(fd);
		return -EINVAL;
	}
	size_t len = (size_t)st.st_size;
	uint8_t *buf = malloc(len);
	if (buf == NULL) {
		close(fd);
		return -ENOMEM;
	}
	size_t got = 0;
	while (got < len) {
		ssize_t n = read(fd, buf + got, len - got);
		if (n <= 0) {
			int err = n < 0 ? -errno : -EIO;
			free(buf);
			close(fd);
			return err;
		}
		got += (size_t)n;
	}
	close(fd);
	*out_buf = buf;
	*out_len = len;
	return 0;
}

static void
intel_evt_hook(const uint8_t *evt, int len)
{
	if (evt[0] == 0xff && len >= 3 && evt[2] == INTEL_EVT_SECURE_RESULT) {
		intel_dl_done = true;
		intel_dl_status = len >= 4 ? evt[3] : 0;
	}
}

static int
wait_vendor_event(uint8_t subevent, uint8_t *status_out, int timeout_ms)
{
	struct timespec end;
	clock_gettime(CLOCK_MONOTONIC, &end);
	end.tv_sec += timeout_ms / 1000;
	end.tv_nsec += (long)(timeout_ms % 1000) * 1000000;
	if (end.tv_nsec >= 1000000000) {
		end.tv_sec++;
		end.tv_nsec -= 1000000000;
	}
	for (;;) {
		struct timespec now;
		clock_gettime(CLOCK_MONOTONIC, &now);
		long long left = (long long)(end.tv_sec - now.tv_sec) * 1000 + (end.tv_nsec - now.tv_nsec) / 1000000;
		if (left <= 0)
			return -ETIMEDOUT;
		uint8_t type, e[PDBT_MAX_PACKET];
		int n = hci_raw_recv(&type, e, sizeof(e), (int)left);
		if (n < 0)
			return n;
		if (type == PDBT_H4_EVT && n >= 3 && e[0] == 0xff && e[2] == subevent) {
			if (status_out != NULL)
				*status_out = n >= 4 ? e[3] : 0;
			return 0;
		}
	}
}

static int
intel_send_fragment(uint8_t frag_type, const uint8_t *data, uint8_t len)
{
	uint8_t params[1 + 252];
	uint8_t r[8];

	if (len > 252)
		return -EINVAL;
	params[0] = frag_type;
	memcpy(params + 1, data, len);
	int n = hci_raw_bulk_cmd(INTEL_HCI_SECURE_SEND, params, (uint8_t)(len + 1), r, sizeof(r), 2000);
	if (n < 0)
		return n;
	if (n >= 1 && r[0] != 0)
		return -EIO;
	return 0;
}

static int
intel_download_sfi(const uint8_t *fw, size_t len, uint8_t hw_variant, uint8_t sbe_type, uint32_t *boot_param)
{
	size_t header_len;

	if (hw_variant <= 0x14) {
		header_len = INTEL_RSA_HEADER_LEN;
		if (len < header_len || le32(fw + INTEL_CSS_VERSION_OFFSET) != INTEL_CSS_VERSION_RSA || sbe_type != 0)
			return -EINVAL;
	} else if (hw_variant >= 0x17) {
		header_len = INTEL_RSA_HEADER_LEN + INTEL_ECDSA_HEADER_LEN;
		if (len < header_len || fw[INTEL_RSA_HEADER_LEN] != 0x06 ||
		    le32(fw + INTEL_RSA_HEADER_LEN + INTEL_CSS_VERSION_OFFSET) != INTEL_CSS_VERSION_ECDSA)
			return -EINVAL;
	} else {
		return -ENOTSUP;
	}

	intel_dl_done = false;
	intel_dl_status = 0;
	hci_raw_event_hook = intel_evt_hook;
	int err = hci_raw_set_bulk_events(true);
	if (err != 0) {
		hci_raw_event_hook = NULL;
		return err;
	}

	// Secure boot CSS header, public key and signature
	if (sbe_type == 0) {
		if ((err = intel_send_fragment(0x00, fw + 0x000, 0x80)) != 0 ||
		    (err = intel_send_fragment(0x03, fw + 0x080, 0x80)) != 0 ||
		    (err = intel_send_fragment(0x03, fw + 0x100, 0x80)) != 0 ||
		    (err = intel_send_fragment(0x02, fw + 0x184, 0x80)) != 0 ||
		    (err = intel_send_fragment(0x02, fw + 0x204, 0x80)) != 0)
			goto out;
	} else {
		const uint8_t *ecdsa = fw + INTEL_RSA_HEADER_LEN;
		if ((err = intel_send_fragment(0x00, ecdsa + 0x000, 0x80)) != 0 ||
		    (err = intel_send_fragment(0x03, ecdsa + 0x080, 0x60)) != 0 ||
		    (err = intel_send_fragment(0x02, ecdsa + 0x0e0, 0x60)) != 0)
			goto out;
	}

	// Stream embedded HCI commands in 4-byte-aligned chunks of up to 252 bytes
	size_t sent = header_len, ready = 0;
	*boot_param = 0;
	while (len - sent - ready >= 3) {
		const uint8_t *cmd = fw + sent + ready;
		size_t clen = 3 + (size_t)cmd[2];
		if (clen > len - sent - ready) {
			err = -EINVAL;
			goto out;
		}
		if (le16(cmd) == INTEL_HCI_BOOT_PARAM_CMD && cmd[2] >= 4)
			*boot_param = le32(cmd + 3);
		ready += clen;
		while (ready >= 0xfc) {
			if ((err = intel_send_fragment(0x01, fw + sent, 0xfc)) != 0)
				goto out;
			sent += 0xfc;
			ready -= 0xfc;
		}
		if (ready > 0 && (ready % 4) == 0) {
			if ((err = intel_send_fragment(0x01, fw + sent, (uint8_t)ready)) != 0)
				goto out;
			sent += ready;
			ready = 0;
		}
	}
	if (ready != 0) {
		err = -EINVAL;
		goto out;
	}

	if (!intel_dl_done) {
		err = wait_vendor_event(INTEL_EVT_SECURE_RESULT, &intel_dl_status, 5000);
		if (err != 0)
			goto out;
	}
	if (intel_dl_status != 0)
		err = -EIO;

out:
	hci_raw_event_hook = NULL;
	(void)hci_raw_set_bulk_events(false);
	return err;
}

static int
intel_reset(uint32_t boot_param)
{
	uint8_t c[3 + 8] = {
		INTEL_HCI_RESET & 0xff, INTEL_HCI_RESET >> 8, 8,
		0x00, 0x00, 0x00, 0x01,
		(uint8_t)(boot_param & 0xff),
		(uint8_t)((boot_param >> 8) & 0xff),
		(uint8_t)((boot_param >> 16) & 0xff),
		(uint8_t)((boot_param >> 24) & 0xff),
	};
	int err = hci_raw_send(PDBT_H4_CMD, c, sizeof(c));
	if (err != 0)
		return err;
	return wait_vendor_event(INTEL_EVT_BOOTUP, NULL, 5000);
}

static void
intel_load_ddc(const struct pdbt_info *info, const char *path)
{
	uint8_t *buf = NULL;
	size_t len = 0;

	if (read_file(path, &buf, &len) != 0)
		return;
	size_t off = 0;
	int ok = 1;
	while (off < len) {
		size_t plen = (size_t)buf[off] + 1;
		uint8_t r[8];
		if (plen > len - off || plen > 255) {
			ok = 0;
			break;
		}
		int n = hci_raw_cmd(INTEL_HCI_WRITE_DDC, buf + off, (uint8_t)plen, r, sizeof(r), 2000);
		if (n < 0 || (n >= 1 && r[0] != 0)) {
			ok = 0;
			break;
		}
		off += plen;
	}
	free(buf);
	if (ok)
		pdbt_log("vendor: %04x:%04x: loaded DDC %s\n", info->vendor, info->product, path);
	else
		pdbt_log("vendor: %04x:%04x: DDC %s failed (continuing)\n", info->vendor, info->product, path);
}

static int
parse_intel_tlv(const uint8_t *data, size_t len, struct intel_tlv_version *v)
{
	memset(v, 0, sizeof(*v));
	if (len < 1 || data[0] != 0)
		return -EINVAL;
	size_t off = 1;
	while (off + 2 <= len) {
		uint8_t type = data[off];
		uint8_t tlen = data[off + 1];
		off += 2;
		if (tlen > len - off)
			return -EINVAL;
		const uint8_t *val = data + off;
		switch (type) {
		case INTEL_TLV_CNVI_TOP:
			if (tlen == 4)
				v->cnvi_top = le32(val);
			break;
		case INTEL_TLV_CNVR_TOP:
			if (tlen == 4)
				v->cnvr_top = le32(val);
			break;
		case INTEL_TLV_CNVI_BT:
			if (tlen == 4)
				v->cnvi_bt = le32(val);
			break;
		case INTEL_TLV_IMAGE_TYPE:
			if (tlen == 1)
				v->img_type = val[0];
			break;
		case INTEL_TLV_LIMITED_CCE:
			if (tlen == 1)
				v->limited_cce = val[0];
			break;
		case INTEL_TLV_SBE_TYPE:
			if (tlen == 1)
				v->sbe_type = val[0];
			break;
		}
		off += tlen;
	}
	return 0;
}

static int
intel_setup(const struct pdbt_info *info)
{
	uint8_t r[255];
	uint8_t all_tlvs = 0xff;
	char sfi_path[256], ddc_path[256];
	uint8_t hw_variant = 0, sbe_type = 0;

	int n = hci_raw_cmd(INTEL_HCI_READ_VERSION, &all_tlvs, 1, r, sizeof(r), 2000);
	if (n == -ENXIO || n == -EOVERFLOW)
		return n;
	if (n < 1 || r[0] != 0) {
		n = hci_raw_cmd(INTEL_HCI_READ_VERSION, NULL, 0, r, sizeof(r), 2000);
		if (n == -ENXIO || n == -EOVERFLOW)
			return n;
		if (n < 1 || r[0] != 0)
			return 0;
	}

	if (n == 10 && r[1] == 0x37) {
		// Legacy Gen 2 version format (8260/8265/9260/9560/AX200/AX201)
		hw_variant = r[2];
		uint8_t hw_revision = r[3];
		uint8_t fw_variant = r[4];
		uint8_t fw_revision = r[5];

		if (fw_variant == INTEL_FW_OPERATIONAL) {
			pdbt_log("vendor: %04x:%04x: Intel firmware already operational\n", info->vendor, info->product);
			return 0;
		}
		if (fw_variant != INTEL_FW_BOOTLOADER)
			return 0;
		if (hw_variant != 0x0b && hw_variant != 0x0c && (hw_variant < 0x11 || hw_variant > 0x14))
			return 0;

		uint8_t bp[32];
		int bn = hci_raw_cmd(INTEL_HCI_READ_BOOT_PARAM, NULL, 0, bp, sizeof(bp), 2000);
		if (bn == -ENXIO || bn == -EOVERFLOW)
			return bn;
		if (bn < 23 || bp[0] != 0 || bp[21] != 0) {
			pdbt_log("vendor: %04x:%04x: Intel boot params failed (%d)\n", info->vendor, info->product, bn);
			return -ENODEV;
		}
		if (hw_variant == 0x0b || hw_variant == 0x0c) {
			uint16_t dev_revid = le16(bp + 4);
			snprintf(sfi_path, sizeof(sfi_path), "%s/ibt-%u-%u.sfi", INTEL_FW_DIR, hw_variant, dev_revid);
			snprintf(ddc_path, sizeof(ddc_path), "%s/ibt-%u-%u.ddc", INTEL_FW_DIR, hw_variant, dev_revid);
		} else {
			snprintf(sfi_path, sizeof(sfi_path), "%s/ibt-%u-%u-%u.sfi", INTEL_FW_DIR, hw_variant,
			    hw_revision, fw_revision);
			snprintf(ddc_path, sizeof(ddc_path), "%s/ibt-%u-%u-%u.ddc", INTEL_FW_DIR, hw_variant,
			    hw_revision, fw_revision);
		}
		sbe_type = 0;
	} else {
		// TLV version format (AX210/AX211/AX411/BE200 and successors)
		struct intel_tlv_version vt;
		if (parse_intel_tlv(r, (size_t)n, &vt) != 0)
			return 0;
		uint8_t hw_platform = (uint8_t)((vt.cnvi_bt >> 8) & 0xff);
		hw_variant = (uint8_t)((vt.cnvi_bt >> 16) & 0x3f);
		if (hw_platform != 0x37)
			return 0;
		if (vt.img_type == INTEL_TLV_OPERATIONAL) {
			pdbt_log("vendor: %04x:%04x: Intel firmware already operational\n", info->vendor, info->product);
			return 0;
		}
		if (vt.img_type != INTEL_TLV_BOOTLOADER)
			return 0;
		if (vt.limited_cce != 0 || vt.sbe_type > 1) {
			pdbt_log("vendor: %04x:%04x: unsupported Intel bootloader (cce=%u sbe=%u)\n", info->vendor,
			    info->product, vt.limited_cce, vt.sbe_type);
			return -ENODEV;
		}
		sbe_type = vt.sbe_type;
		uint16_t cnvi = pack_cnvx_top(vt.cnvi_top);
		uint16_t cnvr = pack_cnvx_top(vt.cnvr_top);
		snprintf(sfi_path, sizeof(sfi_path), "%s/ibt-%04x-%04x.sfi", INTEL_FW_DIR, cnvi, cnvr);
		snprintf(ddc_path, sizeof(ddc_path), "%s/ibt-%04x-%04x.ddc", INTEL_FW_DIR, cnvi, cnvr);
		if (access(sfi_path, R_OK) != 0) {
			char usb_sfi[256], usb_ddc[256];
			snprintf(usb_sfi, sizeof(usb_sfi), "%s/ibt-%04x-%04x-usb.sfi", INTEL_FW_DIR, cnvi, cnvr);
			snprintf(usb_ddc, sizeof(usb_ddc), "%s/ibt-%04x-%04x-usb.ddc", INTEL_FW_DIR, cnvi, cnvr);
			if (access(usb_sfi, R_OK) == 0) {
				strlcpy(sfi_path, usb_sfi, sizeof(sfi_path));
				strlcpy(ddc_path, usb_ddc, sizeof(ddc_path));
			}
		}
	}

	uint8_t *fw = NULL;
	size_t fw_len = 0;
	int err = read_file(sfi_path, &fw, &fw_len);
	if (err != 0) {
		pdbt_log("vendor: %04x:%04x: cannot read %s (%s)\n", info->vendor, info->product, sfi_path,
		    strerror(-err));
		return -ENODEV;
	}

	pdbt_log("vendor: %04x:%04x: loading %s (%zu bytes, variant 0x%02x, sbe %u)\n", info->vendor, info->product,
	    sfi_path, fw_len, hw_variant, sbe_type);
	uint32_t boot_param = 0;
	err = intel_download_sfi(fw, fw_len, hw_variant, sbe_type, &boot_param);
	free(fw);
	if (err == -ENXIO || err == -EOVERFLOW)
		return err;
	if (err != 0) {
		pdbt_log("vendor: %04x:%04x: firmware download failed (%d)\n", info->vendor, info->product, err);
		return -ENODEV;
	}

	err = intel_reset(boot_param);
	if (err == -ENXIO || err == -EOVERFLOW)
		return err;
	if (err != 0) {
		pdbt_log("vendor: %04x:%04x: Intel reset into operational firmware failed (%d)\n", info->vendor,
		    info->product, err);
		return -ENODEV;
	}
	pdbt_log("vendor: %04x:%04x: operational firmware booted\n", info->vendor, info->product);

	intel_load_ddc(info, ddc_path);

	static const uint8_t event_mask[8] = { 0x87, 0x0c, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00 };
	(void)hci_raw_cmd(INTEL_HCI_SET_EVENT_MASK, event_mask, sizeof(event_mask), r, sizeof(r), 2000);
	return 0;
}

int
vendor_setup(const struct pdbt_info *info)
{
	uint8_t r[16];

	if (info->vendor == INTEL_USB_VENDOR) {
		int err = intel_setup(info);
		if (err != 0)
			return err;
	}

	// the controller answers at all, and with which version
	int n = hci_raw_cmd(0x1001, NULL, 0, r, sizeof(r), 2000);
	// the controller went, or the kernel lost packets: the daemon starts over
	if (n == -ENXIO || n == -EOVERFLOW) {
		pdbt_log("vendor: %04x:%04x: %s\n", info->vendor, info->product,
		    n == -ENXIO ? "the controller is gone" : "packets lost");
		return n;
	}
	if (n >= 9 && r[0] == 0)
		pdbt_log("vendor: %04x:%04x HCI %u rev %04x LMP %u manufacturer %u subversion %04x\n", info->vendor,
		    info->product, r[1], r[2] | r[3] << 8, r[4], r[5] | r[6] << 8, r[7] | r[8] << 8);
	else
		pdbt_log("vendor: %04x:%04x: no version (%d)\n", info->vendor, info->product, n);

	// The host starts with a reset and the LE commands. A controller that refuses them is BR/EDR only, or
	// waits for firmware PureDarwin does not have: nothing can use it, and the host would retry its start
	// every 100 ms. A failure can also pass (a reply lost, a controller still starting), so it is tried 3
	// times, 1 s and 2 s apart; then said once, and nothing until it goes.
	for (int attempt = 1;; attempt++) {
		const char *what = "a reset";
		n = hci_raw_cmd(0x0c03, NULL, 0, r, sizeof(r), 2000);
		if (n >= 1 && r[0] == 0) {
			what = "LE commands";
			n = hci_raw_cmd(0x2002, NULL, 0, r, sizeof(r), 2000);
		}
		if (n == -ENXIO || n == -EOVERFLOW)
			return n;
		if (n >= 1 && r[0] == 0)
			return 0;
		if (attempt == 3) {
			pdbt_log("vendor: %04x:%04x does not take %s (%d): a Bluetooth LE host cannot use it as it is, it "
			    "may need firmware; waiting until it goes\n", info->vendor, info->product, what, n < 1 ? n : r[0]);
			return -ENODEV;
		}
		pdbt_log("vendor: %04x:%04x does not take %s (%d), trying again\n", info->vendor, info->product, what,
		    n < 1 ? n : r[0]);
		sleep((unsigned)attempt);
	}
}
