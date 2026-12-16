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

## Replay stopped at row 134

The full process advanced through the WHNF memo wrapper in row 127
and the repaired equality proofs through row 133. During initialization
of `Source_indexed_fast_prop`, HOL reported `TAC_PROOF: Unsolved goals`.
The log identifies the module, without an individual theorem index.
The final executable exited 2 after 570.739 seconds. Its peak sampled
RSS was 407,347,200 bytes. The driver exited 1.

The [independent review](review_failed.py) reconstructed the staged
files, expected commands, original prefix and loading order. It
[verified](diagnosis.json) 23 receipts and 3,243 inputs. The
[archive](build.tar.gz) compared exactly with the original build.
Verify [its digest](build.tar.gz.sha256) from the repository root.
The [extension](hol_knot_extension.py.gz) and
[lexer](hol_knot_wildcards.py.gz) used here are preserved for
reproduction with this revision's original Linux dependencies.
There is no export audit for this attempt or change in registration.
