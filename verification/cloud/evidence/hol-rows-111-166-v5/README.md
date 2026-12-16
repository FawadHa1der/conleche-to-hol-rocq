# Supply the mode argument to the cached simulation

The [row 145 replay](../hol-rows-111-166-v4/README.md) reached
the declaration checks. Matching the simulation premise specializes
the environment and index, leaving both fuel and mode quantified.
Supply both arguments before passing the result to the local call
proofs at 145.3, 145.4 and 146.4. Row 152 already does so.

The [41 tests](tests.log) cover the source shape, earlier selected
targets, the exact three changed tactics, and reversal to the original
quotations. The [prior tactics](prior-hol_walk_field_tactics.py.gz)
match the file used for the previous trial. The checks are static.
Integrated replay and independent registration review are required.
`full_port_complete=false`.
