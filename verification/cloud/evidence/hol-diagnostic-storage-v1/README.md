# Focused HOL diagnostic storage

The [roster](roots.txt) contains 62 temporary compilation trials and
four isolated focus runs. No accepted replay, predecessor, source tree,
compiler installation, current proof directory or audit is eligible.
All trial sources, plans, requests, receipts, admissions and final
memory reports stay in their original places. The [tool](../../hol_diagnostic_storage.py)
archives only these products and observations.

| Object | Count | Original bytes |
|---|---:|---:|
| Trial bytecode | 66 | 362,914,267 |
| OCaml objects | 614 | 49,722,573 |
| OCaml interfaces | 614 | 2,246,777 |
| Command logs | 132 | 179,840,801 |
| Samples | 132 | 24,312,542 |
| Total | 1,558 | 619,036,960 |

Every eligible object is a regular single-link file. The manifest
covers all 3,118 original entries in these directories, including
untouched files and directories. The reviewed roster and metadata
digests are fixed in the tool. Each compile output must match its
successful receipt and the executable diagnostic's inputs. The logs
and samples must match the original evidence hashes. No target is
selected from an archive path. No historical command is executed.

## Pack while idle

Run at the repository root with the original user and group. Pause
proof runs, diagnostic checks, other storage operations and historical
readers, including between commands. The proof and native-directory
locks are advisory. The process check can detect named proof drivers and
direct command-line references. It cannot detect every unrelated reader.

Publish the tool, [tests](../../test_hol_diagnostic_storage.py) and roster
before packing. Verify that no active run needs these files. Preserve the
original trial directories. The archive is written once with exclusive
creation, then fully decompressed and compared byte for byte.

```sh
set -euo pipefail
set -C
tool=verification/cloud/hol_diagnostic_storage.py
d=verification/cloud/evidence/hol-diagnostic-storage-v1
python3 -B verification/cloud/test_hol_diagnostic_storage.py -v
python3 -B "$tool" pack > "$d/manifest.json"
sha256sum "$d/manifest.json" "$d/products.tar.zst"
```

Review and commit the exact archive and manifest. Keep their digests
independently. A failed pack can leave an incomplete output. Inspect
such files and put them aside before any retry. Never use a partial
archive for recovery.

## Retire

Set `p` to the independently reviewed manifest SHA-256. The tool
requires identical checkout and raw Git bytes for every publication.
Check for all 1,558 eligible files and 619,036,960 bytes in the dry run.

```sh
python3 -B "$tool" verify --sha256 "$p"
python3 -B "$tool" retire --sha256 "$p"
```

After review, apply once and check for zero remaining eligible files.

```sh
python3 -B "$tool" retire --sha256 "$p" --apply
python3 -B "$tool" verify --sha256 "$p"
python3 -B "$tool" retire --sha256 "$p"
```

## Restore

Restore after an interruption, before repeating historical checks or
before moving these diagnostic trees. Allow the original size, 1,558
inodes and filesystem headroom. The tool validates the archived bytes
and surviving originals first. It publishes each recovered member
through a checked unnamed file with a no-replace link. Linux O_TMPFILE
and /proc/self/fd support are required.

```sh
tool=verification/cloud/hol_diagnostic_storage.py
python3 -B "$tool" restore --sha256 "$p"
python3 -B "$tool" restore --sha256 "$p" --apply
python3 -B "$tool" verify --sha256 "$p"
```

Check that all 1,558 products are present. Recovery preserves bytes,
file modes, original user and group, and recorded file access and
modification times in nanoseconds. It restores changed directory
timestamps. Later readers can advance access times. Inode numbers and
change times may differ.

This is a storage review only. All historical outcomes stand.
`proof_acceptance=false`, `full_port_complete=false`.

## Applied storage change

Commit `70793eead` published the recovery data before retirement.
[Retirement](apply-retire.json) covered 1,558 products with 619,036,960
logical bytes. [Verification](post-verify.json) found no remaining working
copies. The [recovery preview](post-restore.json) matched all counts.
Use this manifest digest for recovery.

```sh
p=1b102a5c4d919f473a15d567a342a6e59304a76f8782e7bab8b5396c8da1e9dc
```
