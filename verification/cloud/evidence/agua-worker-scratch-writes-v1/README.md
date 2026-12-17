# Writes to live scratch lists

The [composition draft](../../../../rocq/AguaLPendingTempListScratchResolved.v)
combines the earlier insertion and geometry facts with a new
[store argument](../../../../rocq/AguaLPendingTempListScratchStores.v).
The proof follows promotion and arithmetic writes, including division
and decimal digits. Its intended result is persistence from Handoff.
The final worker theorem retains its other execution, size, order,
header and table premises.

The [inventory](queries.json) includes 96 public statements in 16 new
files. The [comparison](compare.py) reconstructs the individual drafts
from their proof prefixes and [original queries](originals.json),
restores one trimmed space on an import line in memory,
verifies all [80 original names](submitted-queries.json) and adds
16 other public lemmas to the new report. There are 97 proof blocks
including one local helper.

All 21 earlier targets remain, along with the new composition and
report. The [two planners](comparison.json) agreed on 6,209 sources
and 83,593 direct imports. The 6,064 compiler candidates require
origin verification. Compile 145 more modules and check all four
grouped reports, including this one, before recursive review.

These statements remain uncompiled. `proof_acceptance=false`,
`full_port_complete=false`.
