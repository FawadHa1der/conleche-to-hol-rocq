# Recover closed IRUN command records

The first two failed 568–715 replays both stopped at command 139.
The [first](../hol-rows-568-715-v1/README.md) stopped at row 568 and
the [second](../hol-rows-568-715-v2/README.md) at row 603. Their original
archives hold the exact JSON bytes of the 138 successful commands in
each prefix. The [tool](../../hol_irun_json_cold.py) can retire and
restore the separate working copies of those 276 requests and 276
receipts. Both failures stand. This operation gives zero proof credit.

Each generation has a separate manifest. The archive and publication
pins, Git checks, unsuccessful terminal status and runtime receipt
come from the [existing log tool](../../hol_irun_log_cold.py).
Keep the [v1 log manifest](../hol-log-storage-v6/manifest.json),
[v2 log manifest](../hol-log-storage-v7/manifest.json), both archives,
all other evidence and the published JSON manifests. The terminal
request and receipt always stay live. The runtime log can be present
or already archived. This operation never writes to the runtime
attempt directory.

## Validation

The failed result fixes command order, names, attempts, command arguments,
input map hashes, outputs and receipt digests. The tool validates all
3,134 archive entries for the selected generation, including the 2,157
local staged inputs, 139 attempt directories and the complete terminal
evidence. It checks the cumulative input map, each successful request
against its receipt, every output hash and all retained attempt files.
No selected JSON appears among the final runtime inputs. Each available
working copy must match the archived bytes and original owner, group,
mode and modification time to the archive's one-second precision.
The plan binds file sizes, hashes and nanosecond times from the live
working copies. Missing copies are allowed only after the plan is
committed. The tool rejects aliases, extra entries and inconsistent
metadata before retirement.

## Prepare both manifests

Run from the repository root as the original user and group. Keep
proof jobs, other storage operations and historical readers idle
throughout, including between supervised commands. The locks are
advisory. The [tests](../../test_hol_irun_json_cold.py) use synthetic
objects, a temporary directory and published driver records. They
never inspect a live build or its archive.

```sh
set -euo pipefail
set -C
d=verification/cloud/evidence/hol-irun-json-storage-v1
tool=verification/cloud/hol_irun_json_cold.py
python3 -B verification/cloud/test_hol_irun_json_cold.py -v
python3 -B "$tool" --generation 1 plan > "$d/v1.json"
python3 -B "$tool" --generation 2 plan > "$d/v2.json"
sha256sum "$d/v1.json" "$d/v2.json"
```

Review both results and retain the SHA-256 values independently.
Publish the tool, tests and manifests before continuing. Use the
appropriate generation number `n` and corresponding reviewed digest
`p` for each invocation.

## Retire

```sh
python3 -B "$tool" --generation "$n" verify --sha256 "$p"
python3 -B "$tool" --generation "$n" retire --sha256 "$p"
```

Expect 276 live files and 276 eligible changes on the first dry run.
Check the byte count against the manifest before proceeding.

```sh
python3 -B "$tool" --generation "$n" retire --sha256 "$p" --apply
python3 -B "$tool" --generation "$n" verify --sha256 "$p"
python3 -B "$tool" --generation "$n" retire --sha256 "$p"
```

Confirm zero remaining live prefix JSON files and zero further changes.

## Restore

Restore first after an interruption, before historical review or
before repacking. Allow the manifest byte count, 276 inodes and
filesystem headroom. Recovery publishes a read-back-verified file
through an unnamed temporary inode and a no-replace link. It restores
the read-only mode, owner, group, original file access and modification
times and the attempt directory modification time. Later readers can
advance access time. Inode numbers and change times can differ.
Linux O_TMPFILE and /proc/self/fd are required.

```sh
tool=verification/cloud/hol_irun_json_cold.py
python3 -B "$tool" --generation "$n" restore --sha256 "$p"
python3 -B "$tool" --generation "$n" restore --sha256 "$p" --apply
python3 -B "$tool" --generation "$n" verify --sha256 "$p"
```

Expect 276 live JSON files after recovery. For a complete historical
working tree, restore the matching archived runtime log separately
using the [first](../hol-log-storage-v6/README.md) or
[second](../hol-log-storage-v7/README.md) log procedure.

`proof_acceptance=false`, `full_port_complete=false`.

## Applied storage change

Commit `70793eead` published the recovery data before retirement.
Retirement covered [276 records for v1](v1-apply-retire.json)
and [276 for v2](v2-apply-retire.json), totaling 547,497,604 bytes.
The [first](v1-post-restore.json) and [second](v2-post-restore.json)
restore previews both reproduced the original counts and sizes.

| Generation | Manifest SHA-256 |
| --- | --- |
| 1 | `a7b4d60187ca8769127ecbbaf9604bfed5eccae0801b26f21c35e7545595f64f` |
| 2 | `116019a329f4a16ac41855bb9449bec2fbe799482d29693c4b10a61e250855ae` |
