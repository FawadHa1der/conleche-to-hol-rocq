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

## Supervised results

Both [runs](review.json) passed all six row 115 proofs, including
SOURCE_CACHED_DEFEQ_SPINE_SIMULATION. The revised proof separates
expression constructors and applies the list lemmas to explicit cached
runs. The run with this proof reached the first failing decomposition
in row 116 in 28.02 seconds. Trial e used ETA_AX in that decomposition
and proceeded through SOURCE_KNOT_PROOF_CALLS_MONOTONE. It stopped
at SOURCE_KNOT_PROOF_TYPE_MONOTONE with a failed MATCH_MP_TAC.
Both commands failed. No row is registered by these diagnostics.

[review.py](review.py) verified the two compilation receipts and two
runtime receipts, including 1,675 distinct files, terminal matches
and exact trace prefixes. The [archive](trials.tar.gz) includes both
trials and their local inputs. Its [digest](trials.tar.gz.sha256) was
checked after GNU tar compared it to the originals. Restore under
`/workspace/.proof-native/hol-beyond-110/future` and use the Linux
environment and checkout from this evidence commit for a fresh review.
The extension driver at the time of the trials is also available at
commit `319e568461d9a735f88e602d67ac979d0a3734ba`.

## Combined replay preparation

The four [comparison tactic edits](../../hol_comparison_tactics.py)
are reversible to the original row 115 ML before the existing wildcard
spacing fix. [49 tests](extension-tests.log) include comparing the
result byte for byte with both archived candidates and matching
all six proof markers and all four receipt inputs. A [dry run](preflight.json)
prepared the unchanged selection of 56 rows, 320 exports and 154
declaration bindings. It did not execute HOL or check the predecessor.
Use commit `cf43301aa6b47ec9d1291925b1ec6952d2fdf319` for review of
the pre-integration diagnostic receipts.
