# One recursive request for worker and numeric call proofs

This request replaces the [110-target selection](../agua-worker-copy-selection-v1/README.md)
before execution. Keep every earlier target in the same order. Add
[AguaLPendingTempSliceOrdered](../agua-worker-copy-loop-v7/README.md)
and [X64NumericInternalCall](../x64-rom-copy-loop-v10/README.md).
The [origin plans](origin-plans.log) contribute 7,117, 35, 30, 2
and 2 distinct modules in order. The [pinned forecast](profile-forecast.json)
hashed 91,663 files and found all 7,186 compiler results. Both
[planning approaches](compare.py) reproduced the same plan and pins
for all 112 targets and 98,068 direct imports. They took [9.1846
and 1.3382 seconds](comparison.json) in a single comparison.
All [108 tests](tests.log) passed.

To reproduce the source plan and pins in a fresh directory, run

```sh
e=verification/cloud/evidence
d="$e/agua-worker-call-audit-v1"
python3 -B verification/cloud/rocq_plan_delta.py unpack \
  "$e/agua-elf-request-rows-v1/plan.json" "$d/inputs" "$d/delta.json" \
  --via "$e/agua-output-report-v1/delta.json"
```

The [request review](check_audit.py) can run with `--origins` on
the five saved plans, `--start` after kernel admission and `--finish`
once the driver exits. Use the interpreter recorded in the launch.
The last mode also runs the [tested receipt checks](../agua-worker-copy-selection-v1/closed_run.py).
The old kernel result is an origin for compiler metadata only.
The recursive run needs all 14,380 inputs, both dependency reports,
a successful process exit and four empty assumption categories.

The worker requires initial invariants and inputs to three call sites.
The numeric reader path stops at the first string interner. The general
internal-call theorem requires the callee hypotheses and all four exits,
including exhaustion. Source and machine correspondence remain open.

`proof_acceptance=false`, `full_port_complete=false`.

## Live request

The [monitored launch](launch-tool-return.json) used the pinned
profile without compiler-only options. The [admission review](inspect-start.log)
matched all 14,380 inputs, the ordered roster, the compiler origins
and 2,013 earlier verdict module entries. The first [progress log](progress/index.jsonl)
was compared with the original attempt. Verify saved chunks offline
with `python3 -B verification/cloud/evidence/agua-worker-call-audit-v1/progress/check.py`.
For live comparison append
`--attempt /workspace/.proof-native/agua-worker-call-audit-v1/evidence/20261217T044144-3c3f0925402d4a61b0e306b4cc600a22`.

After a disconnect, check this attempt, the driver process, its Linux
wait status and the final receipts before considering a new request.
Each count in a progress snapshot records libraries started. Only a
completed kernel run and review can advance the checked boundary.

## Completed kernel check

The [same Linux process](driver-exit.json) exited normally with
status zero. The [terminal tool return](terminal-tool-return.json)
agrees. The [closed review](inspect-finish.log) verified the five
preflight commands, both coqdep reports and all 14,380 inputs. The
[recursive kernel summary](kernel-summary.txt) has four empty
assumption categories. All 7,186 ConLeche libraries were checked for
the 112 targets. This includes 69 modules beyond the 7,117-library
audit and all of its earlier entries.

The [kernel receipt](kernel-receipt.json) covers 7,318.66 seconds and
62,885 samples. Peak sampled group RSS was 12,712,427,520 bytes and
the minimum headroom was 7,778,095,104 bytes. All ten [snapshots](inspect-prefixes.log)
matched the original attempt. The [archive](build.tar.gz.sha256) was
compared to the build, excluding object files. The [compiler review](check-origins.log)
hashed 91,467 files and verified all 7,186 successes with no missing
markers. Keep this build and its origins available.

This check covers the 240-step mapped call from the anonymous miss
and the general register-argument theorem. It excludes the newer
interner specialization, allocation guard and worker list proofs.
Machine exhaustion, the remaining reader and installation, worker
correspondence and both end-to-end ports remain open.

`recursive_kernel_checked=true`, `proof_acceptance=false`,
`full_port_complete=false`.
