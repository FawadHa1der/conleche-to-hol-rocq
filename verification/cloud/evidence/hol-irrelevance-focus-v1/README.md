# Focused HOL Light row 116 trials

The [prior trial](../hol-comparison-focus-v1/README.md) stopped at
SOURCE_KNOT_PROOF_TYPE_MONOTONE. The two [candidates](candidates.tar.gz)
specialize the bind rule using explicit operands. The second also
replaces the broad proof search for the right-hand simulation with
a direct application of the comparison theorem.

The [static comparison](prepare.py) kept the 16 declarations of the
proof-irrelevance file, 17 selected theorem statements across rows 115
and 116, the 87 prerequisite proofs and the order of 472 trace labels.
Two source line numbers change by five. See [results](prepare.log).
The archive uses the original working directory
`/workspace/.proof-native/hol-beyond-110/future`. Run the comparison
there with the checkout's `verification/cloud` on `PYTHONPATH`.

No HOL execution is claimed by this comparison. Registration remains
at row 110. `full_port_complete=false`.

## Supervised trials

[Trial f and trial g](review.json) each compiled and ran with 1,638
runtime inputs. Trial f passed the earlier type monotonicity step. It
stopped at SOURCE_CACHED_PROOF_IRREL_RIGHT_SIMULATION after 469 markers
with a tactic list length mismatch. The direct comparison proof in g
reached all 472 markers and the exact end event in 28.22 seconds of
runtime. This covers all 17 selected proofs in rows 115 and 116.

[Review](review.py) checked both process outcomes, all four receipts
and 1,678 distinct files. The [archive](trials.tar.gz) contains the two
builds with original command logs, samples and candidates. Its
[checksum](trials.tar.gz.sha256) was verified after comparing to disk.
Restore the archive to the directory above. Reproduce the receipt check
with the extension files at `b28f171fe12b6b7842522fe0270345c3da53bad7`
and the pinned Linux installation. The isolated run omits registration.
The reviewed prefix remains at row 110. `full_port_complete=false`.

## Full replay preparation

The [eight staged edits](../../hol_irrelevance_tactics.py) restore
byte for byte to the historical source. The successful candidate has
six wildcard positions including two inside proof tactics. After
spacing, its bytes match both successful compiler and runtime inputs.
[All 50 tests](extension-tests.log) passed with the real set audit
trace, including the exact order of all eleven row 116 exports.
The [first test run](extension-tests-without-trace.log) skipped the
trace mutation test. The [dry run](preflight.json) still prepares
56 rows, 320 exports, 154 declaration bindings and 23 commands.
It does not check the predecessor or register proofs. To repeat
the original trial input review use commit
`7589bfed999d0a6faf5f7bb9fd5f0e6f30e4cefa`.
