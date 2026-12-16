# Focused HOL replay of rows 117–119

Both commands stopped before the end of the selection. The
[receipt review](review.json) checked 1,683 distinct files, the four
receipts, complete command logs and the ordered trace up to each error.
For a repeat inspection use the inputs at
`dca076cfc43e4a51fc645b3da454828d1e5f4fdc`, restore the trials under
`/workspace/.proof-native/hol-beyond-110` and run
`python3 -B review.py` with the original toolchain and inputs.

* [Trial a](trial-a.tar.gz) reached 509 completed events, then the
  search for SOURCE_KNOT_FABRICATION_WITNESSES exceeded its depth.
* [Trial b](trial-b.tar.gz) specialized the nested binds and used
  explicit witnesses for the reachable cache states. It completed
  524 events, including all four row 117 and six row 118 exports,
  before a parse error at SOURCE_INDEXED_TOWER_SLOTS in row 119.
  Its exit status is failure.

The [staged tactics](../../hol_fabrication_tactics.py) reverse to
the historical text. The staged source for row 117 matches the
successful portion of trial b byte for byte. The
[lexer changes](../../hol_knot_wildcards.py) separate the adjacent
dot and negation in rows 119, 124, 125, 126, 134 and 147. Each
change records an inverse and checks its quotation against an
independently prepared observer. [55 tests](candidate-tests.log)
passed and the [preview](candidate-preflight.json) selects 320 exports
in 56 rows. The spacing changes still need a live replay.

The registered prefix ends at row 110. `full_port_complete=false`.
