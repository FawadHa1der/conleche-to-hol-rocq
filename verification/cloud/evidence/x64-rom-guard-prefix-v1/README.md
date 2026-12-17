# Match the first 24 instructions from ca_start

The [source comparison](comparison.json) retains the 1,801 modules of
[the mapped comparison](../x64-rom-check-agreement-v2/README.md) and
adds seven proof modules and [38 assumption queries](queries.json).
The two planners agree on 1,809 modules, 27,385 imports and 23 targets.

The draft compares entire instruction effects at the visited states
and factors the same numeric execution at the start of descriptor
stores. It keeps the possibility of an earlier terminal when the caller
supplies an address inside the checker text. It retains the remaining
stream in the continuing case. The comparison beyond the guard still
has an independent stream. The descriptor stores, tail and later
segments remain to be aligned.

Source checks give no compiler or kernel credit.
`proof_acceptance=false` and `full_port_complete=false`.
