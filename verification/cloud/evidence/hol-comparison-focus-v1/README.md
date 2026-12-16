# Focused comparison and projection diagnostics

The [previous comparison trial](../hol-whnf-trials-v1/README.md)
timed out in the last spine proof of row 115. The
[revised candidate](staged-source.tar.gz) changes the proof strategy.
The [preview](comparison-preview.log) prepared 17 statements from
rows 115–116 against 87 prerequisites. The [next selection](focus-preview.log)
prepared 19 statements from rows 117–119 against 116 prerequisites.
The [six tests](focus-tests.log) cover the selected exports,
rejection of altered statements and the independent projection probes.

The [hashed archive](staged-source.tar.gz.sha256) contains the two
diagnostic selectors, tests, usage notes and the staged comparison
candidate. The directories `future` and `after116` are relative to
`/workspace/.proof-native/hol-beyond-110`. Run from the checkout root
with `PYTHONPATH=verification/cloud` and Python bytecode writes disabled.

All results above are static. No focused run substitutes for the
combined replay and independent registration review. The registered
prefix ends at row 110. `full_port_complete=false`.
