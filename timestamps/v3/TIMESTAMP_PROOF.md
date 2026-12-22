# Cryptographic Timestamp Proof — paper_closed-geodesic-reciprocal-lengths (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_closed-geodesic-reciprocal-lengths (v3)`
- **Proof Package Generated:** `2026-12-22 21:51:49 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `347611824909fcef50fed23702a2db0d41f6f853d56e4431ce8f530b06ec4186`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 21:51:42 UTC** (signed by DigiCert, serial `0x8E801622C1F9BB8DD2B7FF118F40CF07`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 21:51 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `closed_geodesic_reciprocal_lengths_v3.pdf` | 571,771 | `0baacb6ef29b5796a69acf789db4c753631599d6c7689bbd9dab2c5df6cdec14` |
| `source.zip` | 41,873 | `5d061bcaebacdf32bfeb798f89768d74ff3be4974b6045ec732ebd9c34011ed6` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `347611824909fcef50fed23702a2db0d41f6f853d56e4431ce8f530b06ec4186`) at **`2026-12-22 21:51:42 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `closed_geodesic_reciprocal_lengths_v3.pdf.tsr` certifies `closed_geodesic_reciprocal_lengths_v3.pdf` (SHA-256 `0baacb6ef29b5796a69acf789db4c753631599d6c7689bbd9dab2c5df6cdec14`) at **`2026-12-22 21:51:42 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `347611824909fcef50fed23702a2db0d41f6f853d56e4431ce8f530b06ec4186`) — **Pending Bitcoin confirmation — submitted 2026-12-22 21:51 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `closed_geodesic_reciprocal_lengths_v3.pdf.ots` certifies `closed_geodesic_reciprocal_lengths_v3.pdf` (SHA-256 `0baacb6ef29b5796a69acf789db4c753631599d6c7689bbd9dab2c5df6cdec14`) — **Pending Bitcoin confirmation — submitted 2026-12-22 21:51 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25544757
- **GitHub:** https://github.com/david44hello/paper_closed-geodesic-reciprocal-lengths/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25544757`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_closed-geodesic-reciprocal-lengths/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_closed-geodesic-reciprocal-lengths`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_closed-geodesic-reciprocal-lengths (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `closed_geodesic_reciprocal_lengths_v3.pdf` and `closed_geodesic_reciprocal_lengths_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
