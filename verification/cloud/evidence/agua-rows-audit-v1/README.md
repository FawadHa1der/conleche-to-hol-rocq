# Recursive audit of mapped main, worker rows and source reports

The [joint plan](selected.json) appends the twelve [live-row roots](../agua-live-rows-v5/README.md)
to all 75 [boot roots](../agua-boot-audit-v1/README.md). This gives
87 targets, 6,868 project modules and 90,687 direct imports. The
6,210 shared modules have the same path, digest and import order.
The plan retains the 27 boot-only entries. Prior failures keep their
own receipts. The [82 tests](tests.log) cover the driver, plan expansion,
dependency resolution, diagnostic selection and reuse forecast.

From the repository root, reconstruct the [delta](delta.json) in a fresh
directory with the following command. Compare both SHA-256 digests to
the plan before use.

```sh
e=verification/cloud/evidence
d="$e/agua-rows-audit-v1"
python3 -B verification/cloud/rocq_plan_delta.py unpack \
  "$e/agua-elf-request-rows-v1/plan.json" "$d/inputs" "$d/delta.json" \
  --via "$e/agua-output-report-v1/delta.json"
sha256sum "$d"/inputs/*.json
```

The [start inspector](inspect-start.py) requires 6,237 objects from
the boot run and 631 from the live-row diagnostic, with original
compiler receipts and dependency hashes. The [finish inspector](inspect-finish.py)
requires a successful recursive run, exactly one visit to every selected
project library and four empty assumption categories. The selection
itself gives no new recursive result. `full_port_complete=false`.

## Launch

Two passes of advisory cache release on idle files preceded launch.
The [tool and evidence pass](idle-tools.json) and [closed build pass](idle-builds.json)
changed no contents. Effective headroom in the [preflight](preflight.json)
was 27,122,438,144 bytes under the 32 GiB cgroup limit. The
[driver](launch-tool-return.json) preserves the 14 GiB process group cap,
7 GiB reserve, 0.1 second sampling and six-hour limit.

The [start check](inspect-start.log) verified all 13,744 request inputs
including the exact object assignments. No fresh compiler was required.
The recursive kernel still checks all selected modules. [Progress records](progress/index.jsonl)
store only the newly appended portions of the log and resource samples.
Each snapshot is individually reconstructed against the running attempt.
Use `python3 -B progress/check.py` here to check the preserved prefixes.
No snapshot establishes a completed proof.

## Terminal session lost during the kernel run

After the environment restarted the tool connection, polling the original
session returned `Unknown process id 93756`. The original Python driver
was still running under PID 1. The live kernel's PID, parent and start
ticks matched its first sample and the accumulating checkpoints.
[The observation](surviving-processes.json) binds both command vectors,
executables, working directories and output paths to the [launch](launch-tool-return.json)
and the kernel request. The [observer](orphan.py) reads Linux procfs.
It does not control the driver or write any original inputs.

The original terminal tool return is unavailable. The [recovery check](check_orphan.py)
requires the same driver's retained Linux exit status, the final driver
summary, kernel receipt, result and launch identities. Observation tool
returns are kept separately. There is no inferred terminal tool return.
The [finish inspector](inspect-finish.py) still requires all kernel,
origin, trace and assumption checks. A live observation gives no proof credit.
