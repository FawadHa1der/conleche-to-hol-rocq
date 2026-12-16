# Focused weak head normal form and comparison proofs

The [row 114 replay failure](../hol-linux-knot-111-166-v2/README.md)
occurred before the rest of the extension could run. The focused
diagnostics exercise the same statements in a smaller context. They
do not extend the checked prefix.

* The first three trials specialize the option value at kexpr,
  instantiate monotonicity at SourceMemoCore F and construct explicit
  option witnesses. Trial c passed the seven selected proofs.
* The next three trials include all eight row 113 exports and the
  first nine of ten from row 114. Specializing the induction and
  fuel lemmas and substituting the option results allowed trial f
  to pass all 488 markers in 64.58 seconds. The last export in
  row 114 needs the full structural context.
* The comparison trials first failed in the local definitional
  equality lemma and then in list simulation. Trial c passed both
  list simulations. The final spine proof reached the 120-second
  wall limit. Row 116 was not reached.

[review.py](review.py) checked the 18 receipts, tool and evidence
hashes, runtime input chains, trace prefixes, both complete traces
and the live terminal results. [Results](review.json) include the
stopping points. The [archive](trials.tar.gz) contains the trial
builds, candidate ML, diagnostic drivers and static tests. It was
compared against the originals with GNU tar and [hashed](trials.tar.gz.sha256).
The certified prefix remains at row 110. `full_port_complete=false`.

The [extension](../../hol_whnf_tactics.py) now stages trial f by five
reversible tactic edits. The [48 tests](extension-tests.log) include
comparison to both archived receipt inputs, reversal to the original
file and preservation of theorem and definition bindings. The
[preview](preflight.json) prepared all 56 source rows without loading
a predecessor. The next full run still requires the verified row 110
predecessor, all proofs and an independent registration review.
