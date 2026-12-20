# Cryptographic Timestamp Proof — paper_closed-geodesic-reciprocal-lengths (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_closed-geodesic-reciprocal-lengths (v1)`
- **Proof Package Generated:** `2026-12-20 10:42:29 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `cd12069461cb73371016e64396146745db06e4b1b1ab5fb97f3040e53d0a7524`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 10:42:23 UTC** (signed by DigiCert, serial `0xA0C6F563775F4629BB8D63513EB3B069`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 10:42 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `closed_geodesic_reciprocal_lengths_v1.pdf` | 457,771 | `18723d79d024f490e02359a2529b111f6c190430c0bdc6307acfb4820128186a` |
| `closed_geodesic_reciprocal_lengths_v1_source.zip` | 24,888 | `1903d4dabd59587a45c31f6fda975889383f3570fbaaace3b4ad4fad84a6839c` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `cd12069461cb73371016e64396146745db06e4b1b1ab5fb97f3040e53d0a7524`) at **`2026-12-20 10:42:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `closed_geodesic_reciprocal_lengths_v1.pdf.tsr` certifies `closed_geodesic_reciprocal_lengths_v1.pdf` (SHA-256 `18723d79d024f490e02359a2529b111f6c190430c0bdc6307acfb4820128186a`) at **`2026-12-20 10:42:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `cd12069461cb73371016e64396146745db06e4b1b1ab5fb97f3040e53d0a7524`) — **Pending Bitcoin confirmation — submitted 2026-12-20 10:42 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `closed_geodesic_reciprocal_lengths_v1.pdf.ots` certifies `closed_geodesic_reciprocal_lengths_v1.pdf` (SHA-256 `18723d79d024f490e02359a2529b111f6c190430c0bdc6307acfb4820128186a`) — **Pending Bitcoin confirmation — submitted 2026-12-20 10:42 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25447466
- **GitHub:** https://github.com/david44hello/paper_closed-geodesic-reciprocal-lengths/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25447466`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_closed-geodesic-reciprocal-lengths/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_closed-geodesic-reciprocal-lengths`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_closed-geodesic-reciprocal-lengths (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `closed_geodesic_reciprocal_lengths_v1.pdf` and `closed_geodesic_reciprocal_lengths_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
