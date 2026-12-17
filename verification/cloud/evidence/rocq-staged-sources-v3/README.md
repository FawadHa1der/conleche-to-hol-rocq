# Staged source recovery for superseded compiler runs

The pinned [manifest](manifest.json) selects a closed set of compiler-only
trials already covered by a published object recovery index. Each generation
has its own manifest, plan and digest. Generations 1 and 2 keep their
original commands. These two new generations have no overlap with them,
the worker-call kernel check or its five direct origins, guard v5, equality
v3 or list-stores v2. The retained successful diagnostics and audit stay
live. No trial selected here can serve as a new origin before recovery.

| Generation | Format | Trials | Reused sources | Logical bytes | Estimated allocation at 4 KiB |
|---|---|---:|---:|---:|---:|
| 3 | Compact retries | 32 | 105,861 | 1,330,310,154 | 1,530,847,232 |
| 4 | Full tar archives | 21 | 36,645 | 630,200,807 | 698,167,296 |

Only staged .v copies belonging to successfully reused modules may be
retired. This includes dependency-report inputs from historical coqdep
commands. The [tool](../../rocq_staged_sources.py) checks every archived
non-object file and every command. It preserves all direct compiler inputs
and outputs, source originals, helper files, command controls, failure
evidence and .vo files. Existing object recovery commands and formats
are unchanged. Some older selections finished compilation successfully.
None of these 53 runs performed a recursive kernel check.

Generation 3 uses each Git-published retry and its original v4 base archive.
Generation 4 uses each Git-published full tar archive. Some tar timestamps
are rounded. The previous object indexes bind all original non-object
timestamps to a single digest per trial. The new plan stores the exact
nanoseconds for each selected source. Even after partial retirement, every
live operation checks the complete timestamp digest using the surviving
files and the saved source timestamps. Recovery requires the surviving
non-object files, the pinned archives, publications, indexes, manifests
and plans. It does not require any corresponding .vo cache. Retain the
existing caches and their recovery parents for the separate object recovery.

## Planning and review

Work at repository root with proofs, driver checks, cache operations and
historical inspections idle. Publish both manifests, the tool, tests and
review scripts before planning. Set `g` to the chosen generation and check
the resulting directory. Verify that no selected trial is a live origin,
then write a fresh plan once. Do not replace an existing plan.

```sh
set -euo pipefail
g=3
tool=verification/cloud/rocq_staged_sources.py
d=verification/cloud/evidence/rocq-staged-sources-v$g
( set -C && python3 -B "$tool" plan --generation "$g" > "$d/plan.json" )
python3 -B "$d/review.py"
sha256sum "$d/plan.json"
```

The review recomputes the selected files from published archives and
compares the plan with the expected roster and totals. It checks that
source times fit the archived precision. Verification of the full historical
timestamp digest needs surviving files and runs in the tool. Commit the
reviewed plan, save its SHA-256 as `p` and keep that value fixed. Check a
dry run before applying any changes. Record free space before and after.
The final dry run must show zero pending changes.

```sh
python3 -B "$tool" retire --generation "$g" --sha256 "$p"
python3 -B "$tool" retire --generation "$g" --sha256 "$p" --apply
python3 -B "$tool" retire --generation "$g" --sha256 "$p"
```

## Recovery order

These source recovery steps now come before the older object-only
instructions, including the working-source requirement for superseded
copies v3. Restore relevant staged sources before any historical inspection,
verification of earlier coqdep inputs, checking prior origin hashes,
repeating a historical launch, object recovery, reuse or re-archiving.
Restore first after any interrupted update. Only recovery may repair an
interrupted directory timestamp. Recovery preserves file contents, modes
and modification times to nanoseconds. Inode numbers, atime and ctime
may change.

Set `g` and `p` to the relevant generation and its published plan SHA-256.
Add `--only BUILD` to both commands to restore a single trial. Check
available space and inodes before applying recovery.

```sh
python3 -B "$tool" restore --generation "$g" --sha256 "$p"
python3 -B "$tool" restore --generation "$g" --sha256 "$p" --apply
```

For batch-wide checks restore sources for every required trial. The
earlier branch group spans generations 2 and 3. The trace group spans
generations 3 and 4. History and Main closed groups use generation 4.
Historical retries may refer to earlier trials as origins. The three
retained diagnostics were launched from guard v4, equality v2 and list v1
respectively. Their original launch inputs require the corresponding
generation 3 sources and historical objects. Follow each earlier object
procedure after source recovery, including any prerequisite shared cache
or successor restoration.

`proof_acceptance=false` and `full_port_complete=false`. Storage only.

## Validation

[83 fixture and regression tests](tests.log) passed.
The tests leave live files unchanged. Review the current inventory
before applying any storage change.

## Reviewed plan for generation 3

Use `0fc85c61cf35f78fde539f25a1b611d2ffa939b75ce2ed15f3f7f32e1d27f024` for `p`.
The [archive comparison](review.json) verified the [plan](plan.json)
for 32 historical trials and 105,861 staged sources. Keep this
digest for dry runs, application and recovery. The [initial disk
record](space-before.log) precedes planning.

The [dry run](before.json) matched the [applied inventory](retired.json)
across all 32 trials. The [follow-up](checked.json) found zero files
remaining to retire. Free space went from 8,309,116,928 to
[9,838,256,128 bytes](space-checked.log) over the planning and recovery
interval. Use the pinned plan to restore the exact staged sources
before consulting superseded trials. No proof status changed.
