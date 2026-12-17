# Recursive shutdown contention audit

Use the [compiled selection](../main-stop-contention-v1/README.md) as
the single origin. Recover its plan and pins in a fresh input folder
with the original delta and the acquired shutdown plan.

```sh
d=verification/cloud/evidence/main-stop-contention-kernel-v1
python3 -B verification/cloud/rocq_plan_delta.py unpack verification/cloud/evidence/main-stop-acquired-v4/plan.json "$d/inputs" verification/cloud/evidence/main-stop-contention-v1/delta.json
python3 -B "$d/test_review.py" -v
```

The [read-only forecast](profile-forecast.json) found all 1,747
compiler results selectable for the 28 targets. The [seven tests](tests.log)
include changed inputs, policies, process observations and summaries.
The [independent reviewer](review.py) pins the compiler markers,
five assumption reports and the 3,502-input kernel manifest. Use the
exact Python path and arguments in that file via `driver_exit.py`.
Run the reviewer with `--start` after kernel admission, and `--finish`
after the driver exits. The Main profile uses recursive `-silent -o`.
Its log records the context summary without a per-library trace.

The forecast and tests have no kernel credit. `full_port_complete=false`.
