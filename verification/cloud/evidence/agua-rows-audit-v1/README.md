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
