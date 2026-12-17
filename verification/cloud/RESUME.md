# Resume after the requested pause on 2026-12-17

**User requested a pause. Wait for an explicit resume.** No proof job
is running at this checkpoint. No VM was provisioned. The goal remains
open. Both `full_port_complete` and `proof_acceptance` stay false.

## First five minutes

1. Read [CONTINUE.md](CONTINUE.md) and [the original Cloud handoff](../CLOUD_HANDOFF.json)
   first, then [STATUS.md](../STATUS.md), [RESULTS.json](../RESULTS.json)
   and [the upstream lock](../../UPSTREAM.lock.json). The JSON handoff
   preserves the earlier migration baseline. This file describes the later
   Linux work. Use the tip of `complete-upstream-port` on
   [FawadHa1der/conleche-to-hol-rocq](https://github.com/FawadHa1der/conleche-to-hol-rocq).
   Keep the descendants of `385e64f150e4ddb0a415c9cd060a5988fcdbda72`.
   The lock's port commit and the requested starting commit are historical.
   Never reset to either. The pause evidence is in `2555a042d`.
2. Inspect actual capacity and job state before any heavy command. Use the
   repo root for all commands below. Keep the original workspace if possible.
   The container had 32 GiB RAM limit, 4 CPUs, no swap and approximately
   1.2 GiB free on a 63 GiB overlay after archiving. Memory and disk change.
   Do not assume process IDs survive or that a missing tool session implies
   a stopped kernel.
3. Preserve all untracked work. The older
   `verification/cloud/evidence/agua-worker-eq-audit-v1/inputs/` is an
   existing materialization. Both files were compared byte for byte
   with its committed delta over the common base. Leave them alone.
   Only stage intended paths. Keep committing and pushing coherent,
   reviewed changes to the branch, verifying the remote SHA each time.
4. Read the [third audit record](evidence/agua-worker-first-miss-audit-v3/README.md).
   The original driver and checker exited. There is no process to resume.
   Do not rerun pause.py or create a terminal-tool-return.json.
5. Verify the archive and the work queue without starting a proof.

```bash
date -u
uname -m
free -h
cat /sys/fs/cgroup/{memory.max,memory.current,memory.high,memory.events,cpu.max}
df -h /workspace
df -i /workspace
ps -C coqchk,coqc,rocq,ocaml,python3.12,git -o stat,pid,ppid,etime,rss,comm
git status --short --branch
git log -5 --oneline
git merge-base --is-ancestor 385e64f150e4ddb0a415c9cd060a5988fcdbda72 HEAD
py=/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12
c=verification/cloud
e=$c/evidence
native=/workspace/.proof-native
q=$e/pause-20261217-v1
old=$e/agua-worker-first-miss-audit-v3
sha256sum -c "$q/drafts.tar.gz.sha256"
sha256sum -c "$old/build.tar.zst.sha256"
"$py" -B "$q/verify.py"
"$py" -B "$old/progress/check.py"
```

With the original workspace, the last command can also use
`--attempt /workspace/.proof-native/agua-worker-first-miss-audit-v3/evidence/20261217T213239-2b80603d35bb4777988d7bdca9219a8f`.
The pinned Python is needed for the original launch identity. On a cold host
without it, Python 3.12 can inspect the offline draft archive. A new proof
run there needs an explicit toolchain and launch review.

## Status that may be reported

| Boundary | Evidence and limits |
| --- | --- |
| Last successful combined recursive audit | [180 targets and 7,664 libraries](evidence/agua-worker-presize-audit-v3/README.md), 52,850 samples, four empty assumption categories, 6,798.426 seconds. This remains the accepted combined component boundary. |
| New compiler evidence | [Worker and mapped return build v7](evidence/agua-worker-first-miss-build-v7/README.md), 6,791 modules, 30 reports, 2,249 distinct names in 394 files. The checked compiler selection includes 1,338 x64 names and 911 worker names. Recursive acceptance is pending. |
| Pending recursive union | 195 roots, 7,721 modules, 112,020 direct imports, 15,450 inputs. [v1](evidence/agua-worker-first-miss-audit-v1/README.md) and [v2](evidence/agua-worker-first-miss-audit-v2/README.md) stopped at the live reserve. [v3](evidence/agua-worker-first-miss-audit-v3/inspect-pause.log) stopped by request after 1,027.442 s, 7,855 samples and 645 library starts. No kernel summary or partial certificate. |
| HOL Light | [Through row 1128](evidence/hol-rows-1002-1128-v3/README.md), 1,469 of 1,758 mathematical sources in the catalogue. There are 289 remaining. This count cannot measure overall proof completion. |
| Separate Lean4Lean experiment | [Recursive replay](evidence/lean4lean-universes-v1/README.md) on 14 libraries including the bridge. Eight closed queries and four empty categories. It is outside the 195-target selection. |

The worker theorem `AguaLPendingRuleRomResolved.preserve` still assumes
a reached, successful env_push and Live and Published on entry.
The mapped `X64ReaderMapped.reader_return` preserves resource and error
cases under ABI, capacity, length, bias, pin prefix, mapping and separation
conditions. Endpoint uniqueness additionally needs an initially unmapped
target. No unconditional ELF verdict follows.

## First proof job after resumption

Use one supervised compiler, kernel or HOL job at a time. Respect the
shared lock, live sampling and the published policies. Run storage
operations, bulk Git operations and cache advice only between proof jobs.
Keep sufficient space for logs and archive publication. If capacity is
still tight, start with the storage or migration section below.

Keep all four direct compiler origins and all of their transitive histories.
They supply 7,186, 40, 7 and 488 objects respectively. Their names are
`agua-worker-call-audit-v1`, `agua-worker-nstr-entry-v5`,
`x64-rom-eq-return-v3` and `agua-worker-first-miss-build-v7`.
Preserve `linux-generated`, `checker-byte-groups-v1`,
`checker-link-segments-v3`, the generated source snapshots and all
source plans, object receipts, logs and helper snapshots.
Earlier storage procedures have omitted some historical files. Restore
required inputs before using historical checks.

The current graph hash is
`f311726ec420443893f1c4b591eee36b11b4f5db725fd2dc3fdd5bc1ca66c8e6`.
The v3 [origin specification](evidence/agua-worker-first-miss-audit-v3/origins.json)
digest is `1caf996fa467726b1babea12eeb417b952a14425470bd597c3557b4e8e438403`.
The kernel request digest is
`4cbf1fc59c69b5f0443c05b871c64d1133366fdc1b3678c407aaeea895082982`.
The terminal session was lost on reconnect. The real driver waitpid
record, receipt, [pause log](evidence/agua-worker-first-miss-audit-v3/pause.log)
and complete non-object archive survive. The receipt reports command
failure and exit -15, the monitored driver reports exit 1. The pause
inspection matched these exact records.

For an identical retry in the existing workspace, choose a *new* build
name. Review the following recipe before running it. The example assumes
v4 is unused. A later revision may already have advanced this boundary.

```bash
set -Ceuo pipefail
name=agua-worker-first-miss-audit-v4
d=$e/$name
test ! -e "$d"
test ! -e "$native/$name"
mkdir "$d"
cp "$old/compare.py" "$d/compare.py"
"$py" -B "$d/compare.py" --stage > "$d/comparison.json"
cmp "$old/delta.json" "$d/delta.json"
"$py" -B "$c/rocq_joint_review.py" --pin "$name" agua-worker-first-miss \
  agua-worker-nstr-entry-v5 x64-rom-eq-return-v3 agua-worker-first-miss-build-v7 > "$d/origins.json"
pin=$(sha256sum "$d/origins.json" | cut -d' ' -f1)
echo "$pin"
"$py" -B "$c/rocq_joint_review.py" --origins "$name" "$pin" > "$d/origin-plans.log"
```

Compare every specification field. Adapt [v3 relocation.py](evidence/agua-worker-first-miss-audit-v3/relocation.py)
in the new directory to v3 as the previous attempt, with the old and
new origin pins. For an unchanged runner only the five helper path
relocations in identity.json should affect its digest. If anything else
changes, stop and explain it explicitly. Register the new name and
digest alongside v3 in test_rocq_joint_review.py. Preserve older tests.
Inspect and commit the reviewed PLAN, delta, origins and tests before launch.

```bash
PYTHONPATH="$c" "$py" -B -m unittest -v test_rocq_incremental test_rocq_joint_review \
  test_rocq_trailing_queries test_rocq_fixed_retry > "$d/tests.log" 2>&1
"$py" -B "$c/rocq_plan_delta.py" unpack "$e/agua-elf-request-rows-v1/plan.json" \
  "$d/inputs" "$d/delta.json" --via "$e/agua-output-report-v1/delta.json"
sha256sum "$d"/inputs/*.json
"$py" -B "$c/release_proof_read_cache.py" --include-native > "$d/idle-cache.json"
"$py" -B "$c/rocq_admission_forecast.py" --profile agua-worker-first-miss > "$d/profile-forecast.json"
```

The original two input digests are
`79793fe2e40f2334eea9d8066ce9f1958ccedc6f1cb6f07d56dd7224c6b2c8eb` for
plan.json and `49556303ae15a37aa6a5dc7d62750e3aa26877d5866ba9ea889a202a82f26ed7`
for pins.json. The same unpack command can reconstruct old inputs using
their own delta under an absent directory. Never overwrite live inputs.

Review headroom before staging. The forecast is advisory. Keep 14 GiB
group RSS cap, 7 GiB reserve, 21,600 s and 0.1 s sampling. Read the frozen
resource review referenced in CONTINUE.md before policy changes.
Generate the literal monitored command with this read-only snippet.

```bash
PYTHONPATH="$c" "$py" -B - "$d/origins.json" "$pin" <<'PY'
from pathlib import Path
import sys
from rocq_joint_review import launch_command, pinned
print(launch_command(pinned(Path(sys.argv[1]).read_bytes(), sys.argv[2])["argv"]))
PY
```

Use that exact `exec` command from the repository root in a single
exec_command call. Do not add shell redirection. Capture the genuine
arguments and result in launch-tool-return.json immediately, following
the v3 shape. The monitor creates driver-start.json, driver.log and
driver-exit.json. Save the actual final write_stdin arguments and
return separately in terminal-tool-return.json if available. If Cloud
loses the tool session, inspect the process tree, waitpid evidence and
receipt before doing anything else. Never invent a return or relaunch
while the first attempt runs.

* When coqchk starts, use the pinned Python with
  `-B verification/cloud/rocq_joint_review.py --start "$name" "$pin"`.
  Preserve its output in inspect-start.log. Record the unique attempt
  path and request digest. Adapt the v3 progress scripts to the new
  pins, paths and attempt. Capture a first complete prefix after the
  first project library starts, then periodic deltas only with sufficient
  margin. Compare the final prefix with the original streams. A prefix
  is evidence of progress only.
* On a zero exit run the same inspector with `--finish`. Require success
  of the complete traversal, all four empty categories, hashes of all
  inputs, targets, samples, receipts, actual compiler origins and both
  dependency reports. Verify the independent origin chain with
  `"$py" -B "$c/rocq_incremental.py" --prefix "$native/opam/conleche-linux" --origin "$native/$name" --check-origins`.
  Follow the [180-root publication](evidence/agua-worker-presize-audit-v3/README.md)
  for storing the exact receipt, summary, earlier selection comparisons,
  independently verified non-object archive and review logs. Preserve
  prior records when adding the new result to STATUS.md, RESULTS.json
  and CONTINUE.md. Only then advance this component boundary.
* On failure preserve every command and all partial results. Match the
  actual failure mode, sample limits, identity, logs, status and absence
  of a kernel summary. Keep the interrupted and failed build names
  immutable. Never label a supervisor stop a successful replay.

## Uncompiled queue and actual x64 obligations

The [47-file archive](evidence/pause-20261217-v1/drafts.tar.gz) is
outside the proof build. The [manifest](evidence/pause-20261217-v1/drafts.json)
binds relative paths, sizes and hashes. Run verify.py first. Extract
only to a new scratch directory, for example in the same workspace.

```bash
scratch=$(mktemp -d "$native/recovery/resume-XXXXXXXX")
tar -xzf "$q/drafts.tar.gz" --no-same-owner -C "$scratch"
```

The 19 post-ROM modules contain 132 intended grouped assumption queries.
No compiler, kernel or external ELF check has accepted these drafts.
Read the HANDOFF, LIST, BRIDGE and PINNED files in their directories.
Review each statement against the actual source before integrating.
The following order is for review and compilation within each group.

| Folder | Work |
| --- | --- |
| post-rom-erase | AguaLPendingRuleErase. Establish erasure and auxiliary table handling. |
| post-rom-index | AguaLPendingRuleIndex, IndexConsts, IndexListCi, IndexList, IndexListStack, all with the AguaLPendingRule prefix. Follow actual promotion and recover pointer provenance. |
| post-rom-restore | AguaLPendingRuleRestore, RestoreBuild, RestoreBridgeStrip, RestoreBridgeGraph, RestoreBridgeBanks, RestoreBridge, all with the AguaLPendingRule prefix. Verify the generated graph and six bank closure checks. |
| post-rom-loaded | X64ReaderLoadedTrace, Call, Dispatch, Return, Pins, File, Identity, all with the X64ReaderLoaded prefix. Join mapped return to the installed image and actual file. |

Use the original [build v7](evidence/agua-worker-first-miss-build-v7/README.md)
as the compiler comparison point. Preserve its 80 roots, all theorem
names and ordered assumption reports. Extend with targeted fresh
compiles and grouped reports via rocq_report_extension.py and
rocq_group_report.py. Require both planners and original dependency
inputs. Keep the worker and x64 compiler selections together for a
later joint recursive check. The live table invariants at loaded
entry, incoming Stack and preservation through repeated promotions,
temporary rows, phase A and handoff need actual caller proofs. Verify
every service premise and both signed branches. Preserve failure and
resource cases.

The native file used by the x64 draft is
`/workspace/.proof-native/recovery/archived-checker-v2.elf`, 2,711,704
bytes, SHA-256
`1f435d5f40e0648523c830f0c00c7e3c788df4f9b315cf17f76f24965f1fa9a6`.
Follow [the earlier image evidence](evidence/agua-elf-request-image-v1/README.md)
and post-rom-loaded/PINNED.md. Set D to the extracted draft directory
if needed, and use the pinned interpreter. Validate the embedded
pins.bin bytes and all 345 pieces / 46 groups. An external file check
alone cannot discharge a concrete kernel-checked file equality or
the actual x64 service, input, return, output and exit obligations.

The [Lean4Lean proof](lean4lean/UniverseBridge.v) at `c134e5948`
provides a separate check of the common numbered universe syntax.
Positive comparison transports to a typed sort derivation with the
well-formedness hypotheses. Equality to zero is exact on con-leche.
A provably equal pair yields different executable comparisons. Retain
this regression when comparing algorithms. A possible follow-up is
composing the successful physical worker trace in
[AguaLPendingGuardOrigin](../../rocq/AguaLPendingGuardOrigin.v#L106-L115)
with prop_exact and sort_rule. Preserve its level invariant, physical
reads, valid memo entries and pin assumptions. No full-checker
equivalence or executable verdict is claimed. The optional
lean-witness/controls drafts contain three one-byte-related NDJSON
fixtures, four uncompiled Rocq files and their checks. Test parser
failures, kernel rejections and resource declines separately.

## HOL Light, disk and the next host

The next [split replay](evidence/hol-rows-1129-1350-v3/README.md)
covers rows 1129–1350, 222 mathematical sources, 780 exports and 187
declarations. The [saved command](evidence/pause-20261217-v1/hol-command.txt)
contains the monitor, exact ordered inputs and pins. It has **not**
run. The offline check compares its nine predecessor result references
and the review through 1128. Preserve all predecessor builds, source
registries and command histories. Check the live inputs, lock, toolchain,
static preview, required free disk and absence of the intended output
before execution. The runner checks an 8 GiB disk floor throughout.
Aim for at least 10 GiB free before starting. Maintain all 114
supervised commands and published budgets. Record the actual launch,
waitpid and terminal evidence. Reconstruct and independently review
the full registry with the split reviewer version 3 before pinning the
joined rows 1351–1417. The final recursive reviews remain mandatory.

* The [third sparse layer](evidence/historical-checkout-v3/README.md)
  omits 550 older archives in addition to 148 prior paths locally.
  Use its restoration instructions before reading affected history.
  [Two earlier stopped builds](evidence/agua-worker-first-miss-stopped-copies-v1/README.md)
  have 15,442 verified duplicate objects retired. Their original
  compiler origins remain indispensable. Restore both before historical
  replay or changes to those six builds. The archive folders
  fourth-proposal, post-pins-duplicates and stopped-presize-objects
  contain **untested storage proposals**. Do not run any mutation from
  the archive. Review, test, verify a reversible plan and preserve its
  exact recovery data first. Never prune the native tree indiscriminately.
* [Local Git attributes](evidence/git-binary-diff-v1/README.md) apply to
  1,015 exact historical binary paths. The raw diff was identical on the
  measured revision. Undo before replacing any named binary with text.
  File cache can still consume several GiB. Leave all resource guards
  intact. Do not overlap proof and storage jobs.
* There was no machine resize interface or connected provider in this
  Cloud session. No provider, region or spend limit was authorized.
  Get explicit authorization before provisioning a paid VM or moving
  data externally. A practical target is an x86-64 Linux machine with
  64 GiB usable RAM, fast single-core CPU, cgroup v2 and 150–200 GiB
  local disk. A 64 GiB host with a 32 GiB container limit does not
  solve the observed constraint. Recheck both host and cgroup.
* On a new host, use the same absolute workspace layout, checkout and
  upstream pins. See [install-linux.sh](install-linux.sh) and
  [activate-linux.sh](activate-linux.sh). The Cloud onboarding draft was
  saved previously. Verify the tool versions and hashes again. Rebuilding
  opam packages of the same version can produce different bytes.
  The Linux runner expects OCaml 5.4.1, Rocq 9.2.0, Camlp5 8.05.03,
  Zarith 1.14 and camlp-streams 5.0.1. Reconstruct the exact pinned
  HOL Light environment separately.
* Git alone does not contain the private compiler builds or a live HOL
  runtime. For object reuse, verify the complete transitive origin
  histories, generated roots, executable and installed-library hashes,
  runtime paths and receipts. For a cold replay, the v3 build archive
  contains all staged source files, plan and pins. Verify all 7,721
  source digests, original generated inputs, graph, imports and ordered
  targets, use a fresh build without old .vo files and review the new
  launch independently. Path or tool changes need new identities.
  A normal VM needs a reviewed host launch and waitpid adapter if
  exec_command is unavailable. Never synthesize Cloud receipts.

Final completion requires both faithful ports, all pinned definition-level
correspondences, actual native x64 execution through the required outcomes,
the independent source and trust reviews, and every required final
recursive audit. No catalogue count, test, standalone comparison or
conditional component result closes this goal.
