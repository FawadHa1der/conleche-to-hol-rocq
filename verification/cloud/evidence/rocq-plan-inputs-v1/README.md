# Lossless storage for planner input copies

Scope is only the pairs under
`/workspace/.proof-native/recovery/plan-inputs/BUILD` or its `inputs/`
child. The utility accepts only `plan.json` and `pins.json` with the
expected private ownership and mode. Archives, proof sources, receipts,
compiler directories, kernel checks and other caches remain untouched.
No proof job or acceptance decision is involved.

The incremental driver stages independent `source-plan.json` and
`source-pins.json` files before compilation. Original compiler controls
and origin checks refer to the build-local copies. The fixed retry
planner accepts any explicit previous plan path. Restore a pair first if
a planner, replay or manual inspection is going to read that raw cache
path. Do not operate while any job, historical reader or input relocation
is active. The tool also takes both proof and recovery locks.

## Review and dry run

Use the repository root and Python with `zstandard` installed. The
original fixture environment used 0.25.0. No command is needed to
install or change a compiler. Create a new plan for fresh pairs. It
reports logical savings and hashes both exact byte sequences after
in-memory compression and a full test decompression. No cache file
is changed. Review the selected names and totals before committing.

```sh
set -euo pipefail
d=verification/cloud/evidence/rocq-plan-inputs-v1
tool=verification/cloud/rocq_plan_input_cache.py
out=$(mktemp "$d/review.XXXXXX")
python3 -B "$tool" plan > "$out"
p=$(sha256sum "$out" | cut -d ' ' -f1)
python3 -B - "$out" <<'PY'
import json,sys
with open(sys.argv[1]) as file:
    plan = json.load(file)
print({k:v for k,v in plan.items() if k != 'pairs'})
print(sorted(plan['pairs']))
PY
test ! -e "$d/$p.json"
mv -n "$out" "$d/$p.json"
printf '%s\n' "$p"
```

Use `plan --only BUILD` for a single new pair, or repeat
`--exclude BUILD` for recent pairs still needed raw. Already compressed
pairs, even rehydrated ones, retain their own reviewed index. A partial
pair blocks planning until its existing operation is recovered. Keep
all older indexes. Commit each reviewed digest-named file and record its
SHA-256 before applying an operation. A changed index or mismatch with
the committed Git blob blocks the operation.

## Apply and verify

Set `p` to the independently reviewed digest. The first invocation below
does a complete preflight without writing to the cache. The next one
publishes the compressed data with a no-replace rename, checks it on
disk and rechecks the original before retiring it. The final verification
checks all compressed digests, original SHA-256 hashes, lengths, metadata
and the decoded provisional plan and pins. Stop on any failure.

```sh
python3 -B "$tool" retire --sha256 "$p"
python3 -B "$tool" retire --sha256 "$p" --apply
python3 -B "$tool" verify --sha256 "$p"
```

Each standard zstd frame includes a checksum and content size. Frame
names are `plan.json.zst` and `pins.json.zst`. Keep the frames in the
private cache and the digest-named index in Git. The index contains no raw
payloads. Sizes on disk may differ from logical sizes. A different
compressor producing different bytes fails closed before retirement.

## Restore or recover an interrupted operation

Use the same digest and exact build name. Omit `--only` and its argument
to restore all pairs in a batch. Allow free space and inodes for missing
raw files.

```sh
name=agua-worker-nstr-entry-v5
python3 -B "$tool" restore --sha256 "$p" --only "$name"
python3 -B "$tool" restore --sha256 "$p" --only "$name" --apply
python3 -B "$tool" restore --sha256 "$p" --only "$name"
```

The last dry run must report zero files to change. Restore never
overwrites existing files. It verifies surviving raw copies and restores
bytes, sizes, file modes and nanosecond mtimes including the containing
directory. Inodes, access and change times are outside this format.
Verified compressed backups remain available after restoration. If
interrupted, restore first, then repeat retirement and verification with
the original digest to finish any missing compressed frames. Never
regenerate the index from partial data or ignore failed hash checks.

`proof_acceptance=false`, `full_port_complete=false`.

## Validation

All [11 fixture tests](tests.log) passed.
The tests leave live files unchanged. Review the current inventory
before applying any storage change.

## Reviewed input copies

The [first index](b62e33c64ff053d30a93783dea9bbf5dea44025022b868da9f3c3adb98d77f72.json)
covers 157 pairs with 365,712,304 raw bytes and 60,535,615 encoded
bytes. For this batch use the following digest.

    p=b62e33c64ff053d30a93783dea9bbf5dea44025022b868da9f3c3adb98d77f72

Keep all frames alongside the earlier inputs under the private cache.
Current compilers and retry plans use the separate build-local files.

The [dry run](before-157.json) and [application](applied-157.json)
matched. All [157 pairs verified](verified-157.json) after compression.
The [independent comparison](review-157.log) matched all 300 files
with a build-local counterpart. All 314 cached files were checked
against their own original bytes and hashes.
