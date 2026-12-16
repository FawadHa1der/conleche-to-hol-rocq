# Replay rows 111–166 with focused comparisons

Use the same checked [row 110 predecessor](../hol-rows-111-166-v2/README.md)
and the corrected row 127 proof. The [29 tactic edits](../../hol_ordered_comparison_tactics.py)
in rows 128–133 preserve all 40 theorem and 26 definition quotations.
After the normal lexer step, the six files are byte-identical to the
[passing focused candidates](../hol-batched-focus-v1/review-joint-g.json).
One repeated pattern match inside the eta proof disappeared. The
definition still requires one wildcard repair. The other 60 sites
in this extension are unchanged.

All [31 tests](tests.log) passed. The earlier loop and batch reviews
reproduced their original JSON using the saved [lexer](../hol-batched-focus-v1/hol_knot_wildcards.py.gz)
and original extension snapshots. See the [space measurement](space.log)
and [exact launch](launch-tool-return.json). The replay requests 56 source
rows, 320 exports, 154 declarations, three types and six type witnesses.
The prior attempts retain their original status. No focused proof
advances registration. `full_port_complete=false`.
