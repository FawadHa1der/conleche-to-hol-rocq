# Extend the paired numeric execution across capacity checking

The [proposed endpoint](../../../../rocq/X64DriverNumericCapacity.v)
uses the [previous entry conditions](../x64-rom-check-a-prefix-v2/README.md).
It advances nine instructions to the capacity checker and compares both
968-step executions from the same remaining bit stream. Both return
the same state and suffix. High-tier AND may consume a flag choice.
The goal reaches the pin comparison at 11,934 steps subject to the
original cut. The pin loop, presize and following reader continuation
remain separate obligations.

The [full plan comparison](compare.py) checks every earlier module,
all four entry premises and all [64 public queries](queries.json)
from six proof files. The [result](comparison.json) adds only these
six and one grouped report to the preceding 1,822 modules. The
[initial proposal](initial/comparison.json) included the same expensive
signed conversion previously observed in the
[store decoder](../x64-rom-store-prefix-v4/decoder-timing.json).
The [proof comparison](check_conversion.py) reproduces the two local
proof replacements from the verified source template and checks every
other input against the first draft. No statement changed.
Run it from the repository root with `PYTHONPATH=verification/cloud`.

Source checks only. Compilation and recursive checking remain pending.
`proof_acceptance=false`, `full_port_complete=false`.
