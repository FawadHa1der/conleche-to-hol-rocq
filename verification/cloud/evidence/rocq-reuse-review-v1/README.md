# Recover reuse records in superseded compiler trials

The proposed storage pass covers only trials whose staged source copies were previously retired under the four rocq-staged-sources plans. It selects the successful reuse marker JSON files in compiled/ and three working summaries, result.json, coqdep.json and dependency-adjacency.json. The original publications already hold these exact bytes. Every other file stays in place. In particular, retain all source and compiler originals, original compile markers, live .vo files, controls, requests, receipts and logs, all kernel directories and all successful current compiler origins.

| Generation | Historical trials | Successful reuse markers | Total candidates | Estimated allocated bytes |
|---|---:|---:|---:|---:|
| 1 | 45 | 168,070 | 168,205 | 1,129,961,505 |
| 2 | 27 | 78,025 | 78,106 | 523,391,196 |
| 3 | 32 | 105,861 | 105,957 | 709,313,353 |
| 4 | 21 | 36,645 | 36,708 | 241,393,363 |
| Total | 125 | 388,601 | 388,976 | 2,604,059,417 |

These estimates use one 4 KiB block per reused marker and the logical sizes of the three summaries. Larger markers, allocation rounding, file metadata, storage layers and Git publication overhead affect actual savings. Review the planned allocation before proceeding. No live plan, compaction or live restore has been run by the author of this proposal.

## Why the selection is bounded

The pinned source plans, actual prior retirements and post-checks identify closed diagnostics only. Every retained object must still match its hash, and every previously retired .vo must belong to the exact published recovery index and match the archived reuse marker. All staged sources selected in that generation must already be absent. The full archive check validates recorded commands, requests, input and output maps, toolchain, markers and failure semantics. Manual stops still use the separate original checks. Both compact archives and full tar archives are read without executing archived code. The generation 4 object-recovery ledger binds the historical nanosecond times that a whole-second tar header can lose.

Every proposed marker is identified through successful reuse of an external compiler receipt. No direct command input or output may be selected. Original receipt checks follow the retained local source, compiled object, direct dependency objects, helper controls and receipt evidence. An old driver which rereads an entire working directory, enumerates its successful markers or rechecks its origin snapshot must restore this group first. Current compiler origins and their original receipts must still pass independently after retirement. Preserve every underlying Git blob, the exact storage driver, all plans, the retained directories and any separate object-recovery stores.

The helper requires the proof and native storage locks. It looks for proof, focus, restore and inspection jobs and exact selected build path components in command lines. It also checks current directories and open descriptors where Linux permits. A cloud sandbox may deny individual /proc/PID/cwd or fd observations. Only EACCES on those additional observations is tolerated. Command-line failures remain fatal. It checks recorded launch and exit pairs and rejects new direct references to a selected trial. A pending monitored proof blocks the operation. The signatures of historical relevant launches are frozen for each generation. The locks are advisory. Keep all other proof work, origin inspections, archive operations, changes to the tracked files and independent readers idle during each pass. Do not select a trial if an unpublished consumer or scheduled job still needs it. An added future reference prevents new retirements and requires separate review. Restoration permits new completed references once all recorded launches have matching terminal records. The full original set of pinned launch and exit pairs must remain unchanged. A v10 path never matches v1 merely because their names share a prefix.

The tool checks each publication against its digest and raw local Git HEAD blob. It rejects path aliases, symlinks, hardlinks, unexpected attributes or owners, changed archives, changed retained evidence and incomplete or partially rehydrated selections. The dry runs do not modify build content. Every selected tree is checked before the first modification. An applied retirement first tests publication into a fresh unpredictable name under the existing private recovery directory on the same filesystem. It uses the actual unnamed inode and /proc/self/fd link mechanism, verifies the linked bytes, metadata and identity, then removes only that probe. Retirement uses fresh verification, compares exact bytes before unlink and runs a full post-check. The authority for restoration stays in Git. Unnamed temporary inodes are verified and linked without replacement. The planned atime and mtime, original modes and user/group are preserved. Ordinary readers can change atime. Recreated inodes, ctime and block allocation can differ. A partial change requires restoration before another retirement.

## Readiness

Use the original Linux user, group and filesystem, with O_NOATIME, O_TMPFILE and /proc/self/fd supported. Install and commit the driver and tests first. Keep each generation's plan and evidence in its own folder. From the checkout root, the synthetic tests use temporary private fixtures and no proof programs. They simulate Git blob availability and corruption. The live tool always checks the actual local Git blobs.

```bash
set -euo pipefail
set -C
py=/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12
tool=verification/cloud/rocq_reuse_review.py
"$py" -B verification/cloud/test_rocq_reuse_review.py -v
```

Set the generation to 1, 2, 3 or 4. Start with one generation and validate the whole sequence before increasing the scope. Use fresh log names after any interruption. Run the live commands only in an idle window. Do not take an external proof lock while invoking this driver since it acquires both locks itself.

```bash
g=1
out="verification/cloud/evidence/rocq-reuse-review-v$g"
test -d "$out"
df -B1 /workspace > "$out/space-before.log"
df -i /workspace > "$out/inodes-before.log"
"$py" -B "$tool" plan --generation "$g" > "$out/plan.json"
sha256sum "$out/plan.json"
```

Review the exact build roster and candidate counts against the table. Record the approved plan digest independently and commit the unmodified plan before any applied operation. The driver will reject an uncommitted plan. Retain all historical checkout files. A reviewed plan can be summarized without opening a working proof directory.

```bash
"$py" -B - "$out/plan.json" <<'PY'
import json,sys
rows=json.load(open(sys.argv[1]))['trials']
print(len(rows), 'trials')
print({field:sum(row[field] for row in rows.values()) for field in ('count','bytes','allocation')})
PY
```

Obtain the independent trusted SHA-256 in the variable pin. Run the dry inspection first and check every command exit. The affected paths and byte counts must agree with the reviewed plan. Before applying to an entire generation, exercise the smaller single-trial recovery below.

```bash
test -n "$pin"
args=(--generation "$g" --sha256 "$pin")
"$py" -B "$tool" retire "${args[@]}" > "$out/before.json"
```

Derive a small trial from the plan in the shell. The command-line check examines ancestor processes too. A literal historical build name in the shell or sandbox launcher can look like another active reader. Avoid including literal trial names in the outer command. Do not run this CLI under a wrapper that retains an expanded historical path in its own command line. These cases are part of their respective plans. Recovery requires the remaining staged-source and object exclusions to stay in their pre-existing retired state during this exercise. Keep permanent evidence of every step. Check space and verify the dry run prior to applying.

```bash
trial=$("$py" -B -c 'import json,sys; rows=json.load(open(sys.argv[1]))["trials"]; print(min(rows,key=lambda name:rows[name]["bytes"]))' "$out/plan.json")
"$py" -B "$tool" retire "${args[@]}" --only "$trial" > "$out/trial-before.json"
"$py" -B "$tool" retire "${args[@]}" --only "$trial" --apply > "$out/trial-retire.json"
"$py" -B "$tool" restore "${args[@]}" --only "$trial" > "$out/trial-preview.json"
"$py" -B "$tool" restore "${args[@]}" --only "$trial" --apply > "$out/trial-restore.json"
"$py" -B "$tool" restore "${args[@]}" --only "$trial" > "$out/trial-checked.json"
```

A complete trial restoration shows zero further changes and no pending timestamp repairs. Only after reviewing the trial, verifying all affected current origin checks, and confirming the entire selected generation is still idle and approved, run the full operation.

```bash
"$py" -B "$tool" retire "${args[@]}" --apply > "$out/retired.json"
"$py" -B "$tool" retire "${args[@]}" > "$out/checked.json"
"$py" -B "$tool" restore "${args[@]}" > "$out/restore-preview.json"
df -B1 /workspace > "$out/space-checked.log"
df -i /workspace > "$out/inodes-checked.log"
```

The first two retirement counts should match plan and dry inspection. The subsequent retire dry run should show zero remaining changes. The restore preview gives the exact count and logical bytes of the original selection. Recheck all affected current compiler origins against their published check-origins logs independently before resuming proofs.

## Restoration order

Reserve space for the selected independent copies and one inode per file, including overhead. Preserve the existing object and staged-source exclusions during this first recovery. Set g, pin, args and out as above. The option --only BUILD restricts both commands to one reviewed trial. Derive the name from the plan as above or select a reviewed row by index without embedding a literal name in the outer command. Apply restoration first after any interruption, including a root or compiled/ directory timestamp change.

```bash
"$py" -B "$tool" restore "${args[@]}" > "$out/restore-before.json"
"$py" -B "$tool" restore "${args[@]}" --apply > "$out/restored.json"
"$py" -B "$tool" restore "${args[@]}" > "$out/restore-checked.json"
```

Then restore the matching rocq-staged-sources generation, any shared cold cache required by the object-recovery procedure, and the earlier object copies. For a batch-wide prior recovery, restore the metadata and staged sources for every member of that batch, even when members span generations. Only then perform a full historical comparison, replay, or direct reuse. Do not run this metadata tool against trees already rehydrated at a lower layer.

This storage work gives no proof credit. proof_acceptance=false and full_port_complete=false.

## Generation 1 applied

The [committed plan](plan.json) has SHA-256
`aa802bc311f6b0857e1c81c8e692836c9538c63c310654be85bbe46ecb11bcab`. It
covers 168,205 records in 45 closed trials. The
[trial retirement](trial-retire.json) and [full trial recovery](trial-restore.json)
matched 761 files and 3,917,829 bytes. The [next preview](trial-checked.json)
had no further changes. All five current origin checks reproduced
their published logs byte for byte.

The [full operation](retired.json) covered 847,535,911 logical bytes.
The [post-check](checked.json) found zero changes and the
[restore preview](restore-preview.json) matched every per-trial
count. Filesystem availability rose to 7,498,694,656 bytes, about
1.18 GB above the preflight value. The [origin hashes after retirement](origins-after.log)
match [those after the trial](origins-trial.log). Reproduce those
checks with the original Python, `-B verification/cloud/rocq_incremental.py`,
the installed Linux prefix, one `--origin` per invocation and
`--check-origins`. Compare stdout against the named published log.

Use generation 1 and the digest above when recovering these 45
trees. Restore this metadata layer before the matching staged
sources, caches and objects. No proof result changes.
