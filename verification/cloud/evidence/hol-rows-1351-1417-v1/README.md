# Replay the complete tail in a single HOL process

A standalone replay starts by loading the entire earlier registry.
The [joined driver](../../hol_knot_joined.py) starts that registry
once. It retains each of the four observers, terminal units and
bootstrap continuations in order. The [comparison](comparison.log)
checks all 24 fields against the independent preview and all
stage metadata against the original standalone selections.

| Stage | Mathematical sources | Exports | Declarations | Registered units after stage |
| --- | ---: | ---: | ---: | ---: |
| [Scan](../hol-rows-1351-1363-v2/README.md) | 13 | 82 | 208 | 1,826 |
| [Bytes](../hol-rows-1364-1392-v2/README.md) | 29 | 213 | 62 | 1,858 |
| [Committed](../hol-rows-1393-1404-v3/README.md) | 12 | 99 | 82 | 1,872 |
| [Callbacks](../hol-rows-1405-1417-v1/README.md) | 13 | 77 | 67 | 1,887 |

The [independent reviewer](review.py) authenticates the predecessor,
rebuilds the 24 requests and input maps and checks all five snapshots
in sequence, beginning with the prior 1,811-unit state. Each final
state becomes the next initial state. The checks include the nested
datatype, prelude equation, publication relation, all 26 datatype
witnesses, seven relation witnesses and all six callback positions.
One failed stage invalidates the entire proposed extension.

Use only after the [long split replay](../hol-rows-1129-1350-v3/README.md)
passes through row 1350. Bind its observed result and independent
review digests in both the driver and reviewer. Keep the standalone
stage controls unchanged. Require the [monitor](../../hol_joined_exit.py),
full reconstruction and fresh review of the actual run. Keep the
3,600-second runtime limit, 7,200-second generation budget and
existing resource checks.

## Source checks

From the repository root run

```sh
export PYTHONPATH=verification/cloud
d=verification/cloud/evidence/hol-rows-1351-1417-v1
python3 -B verification/cloud/hol_knot_joined.py
python3 -B "$d/review.py" --offline
python3 -B "$d/compare.py"
python3 -B -m unittest -v test_hol_knot_joined
python3 -B -m unittest discover -s "$d" -v
```

The [17 driver tests](runner-tests.log) and [six review tests](tests.log)
include synthetic observations and tampering. An initial display
helper [matched the fields](compare.log) and then looked for the
standalone key `expected_commands`. The [corrected comparison](compare-joined.log)
uses `commands`. The [per-stage check](compare.py) matches both
standalone previews as well. No live replay has been credited here.

`proof_acceptance=false` and `full_port_complete=false`.

## Retaining both controls inherited from row 715

The [full-registry regression](../../test_hol_knot_joined_registry.py)
starts with the published row 715 result and projects each source
selection through row 1417. It detected an IRUN name collision in the
[split renderer](../hol-rows-1129-1350-v3/README.md). The [revised
driver tests](runner-tests-registry.log), [review tests](tests-registry.log)
and [three full-registry tests](registry-tests.log) pass with all
1,887 proposed units accounted for. The driver and independent
previews remain byte-identical to their earlier versions. The
projection does not run the mathematical proofs.

Reproduce the added regression with `PYTHONPATH=verification/cloud python3 -B -m unittest -v test_hol_knot_joined_registry`.

## History retry and projection check

The current controls follow the version 3 history retry and the
[revised split observer](../hol-rows-1129-1350-v3/README.md).
The [new previews](../hol-rows-1129-1350-v3/compare-projection.log)
are byte-identical to the previous joined ones. All 24 fields agree
with the reviewer. [Driver and registry tests](runner-tests-projection.log)
and [all six reviewer tests](tests-projection.log) passed offline.
Keep the row 1350 result and review pins empty until both are available.
