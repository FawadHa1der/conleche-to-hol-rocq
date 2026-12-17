# Numeric traversal from the Eq vector write

Extend the [unlaunched vector selection](../x64-rom-eq-vector-v1/README.md)
with one proof for an arbitrary word-sized count. Its intended
application uses the exact next PC, counter, memory, registers
and unused choice stream at count 50, index 2 and cursor 12.
The compiler theorem links that numeric drive to the inlined
recursion and the original source exit. On a successful return
the source history contains 50 checked writes to indices 2–51.
It describes source events. The conclusion allows plain errors,
aborts and physical exhaustion. It does not establish successful
traversal or termination of the full checker.

The [two source planners](compare.py) matched on all 1,688 modules
and 24,497 imports. The [selection](comparison.json) keeps both
targets and all seven vector files unchanged, and adds five files.
Check this request once against [Eq return v3](../x64-rom-eq-return-v3/README.md)
in place of a separate vector request. Reproduce the comparison
from the repository root with

```sh
python3 -B verification/cloud/evidence/x64-rom-names-loop-v1/compare.py
```

Compilation and recursive checks are pending.
`proof_acceptance=false`, `full_port_complete=false`.
