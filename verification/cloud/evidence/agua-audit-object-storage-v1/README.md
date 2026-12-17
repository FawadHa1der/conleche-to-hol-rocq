# Historical Agua audit objects

This archive preserves copies of existing Rocq compiler objects on the same
Linux worker. Its only eligible files are independent mode-0600 direct
`.vo` children in the following four audit directories.

| Audit | Kernel outcome | Modules | Targets | Object bytes |
| --- | --- | ---: | ---: | ---: |
| `agua-linked-audit-v1` | Checked | 5,535 | 48 | 254,932,311 |
| `agua-ordered-audit-v1` | Checked | 6,002 | 57 | 301,739,559 |
| `agua-open-combined-audit-v1` | Stopped for memory reserve | 6,204 | 71 | 311,855,420 |
| `agua-boot-audit-v1` | Checked | 6,237 | 75 | 313,297,513 |

The four stores contain 23,978 copies totaling 1,181,824,803 logical bytes.
Net savings depend on filesystem allocation and storage for the new archive
in the checkout and Git. The later `agua-rows-audit-v1` remains a donor for
another recovery tool and stays intact. Retain all sources, command logs,
controls, markers, receipts, directory trees, published archives, original
compiler stores and other proof evidence. Restore these four stores before
any historical replay, input check or direct reuse that needs their objects.

This procedure performs no proof work. Three checks retain their original
four empty assumption categories. The open-combined stop after 645 library
starts confers no partial credit. `full_port_complete=false` and
`proof_acceptance=false` throughout.

## Prerequisites

Run from the repository root with the original user and group. Keep proof
jobs, other storage work, historical readers and Git changes idle throughout
each operation. The driver checks the Linux proof lock, the native directory
lock and known process names. Locks are advisory. Use a Linux filesystem
supporting `O_NOATIME`, nanosecond times and `O_TMPFILE` publication through
`/proc/self/fd`. The codec is `/usr/bin/zstd`.

Keep the reviewed pins, original publications and helper scripts in the
checkout. The driver checks published bytes against SHA-256 and the local
Git HEAD. Pinning includes the original compressed build archives and
command evidence. It reconstructs each historical closure, original compiler
receipt references, dependency hashes, kernel arguments, exact kernel input
hash map and resource policy. It checks the retained files against the
historical archive and binds their full-resolution modification times.

## Pack once

Commit `pins.json` before packing. Run the tests with a Python interpreter
supporting strict zip. In a fresh evidence directory already containing this
README and pins, use shell noclobber protection for the new manifest.

```sh
d=verification/cloud/evidence/agua-audit-object-storage-v1
tool=verification/cloud/rocq_audit_objects.py
python3 -B verification/cloud/test_rocq_audit_objects.py -v
( set -C && python3 -B "$tool" pack > "$d/manifest.json" )
```

Continue only after successful exit. The pack command creates new numbered
`objects-*.tar.zst` files exclusively. It stores identical objects once per
SHA-256 across all four trees and independently reads each archive back,
comparing all live copies byte for byte. Each part has a 44 MiB budget for
tar headers and padded payloads before final tar padding and compression.
The manifest binds every file name to a digest, mode, modification time,
size and access time, plus per-tree ownership and directory metadata.
Packing leaves all original copies in place. Never treat partial output
from an interrupted pack as complete.

Review the manifest and the output of the following command. Record the
approved manifest digest independently, then commit and preserve the
entire recovery set including every part before considering retirement.

```sh
sha256sum "$d/manifest.json" "$d"/objects-*.tar.zst
```

## Verify and retire

Set `pin` to the independently approved SHA-256 of the manifest. Each
command checks all four historical stores and all parts. Review each dry
run and exit status before the corresponding action. A full initial
inventory has 23,978 objects, with no changed roots. The final inventory
after retirement should have zero live objects.

```sh
python3 -B "$tool" verify --sha256 "$pin"
python3 -B "$tool" retire --sha256 "$pin"
python3 -B "$tool" retire --sha256 "$pin" --apply
python3 -B "$tool" verify --sha256 "$pin"
```

## Restore or recover after interruption

Allow enough free blocks and inodes for independent copies. All four
retained directory trees and recovery parts must still be present. Use
restore after an interrupted mutation, including a possible change in
root modification times. Existing copies are verified and never replaced.

```sh
python3 -B "$tool" restore --sha256 "$pin"
python3 -B "$tool" restore --sha256 "$pin" --apply
python3 -B "$tool" verify --sha256 "$pin"
```

Restoration writes each missing object into an unpublished private inode,
checks its bytes and metadata, then publishes it without replacing any
path. It restores recorded file and affected root access and modification
times. Ordinary readers can subsequently advance access times. Recreated
objects have fresh inode numbers and Linux assigns change times. Every
applied operation rechecks the archived and retained evidence, requires
the intended live count and compares all surviving bytes. Complete
restoration should again show 23,978 live copies.

## Applied storage change

Commit `494f40764` published the recovery data before retirement.
[Applied retirement](applied.json) covered all 23,978 objects. The
[verification](post.json) found zero remaining working copies and the
[recovery preview](restore-dry.json) matched the original count and size.
Use this manifest digest for recovery.

```sh
pin=7f23392c12d28d353e7361b178580cd89b82f1a52908dcae2e44cb98a617b256
```
