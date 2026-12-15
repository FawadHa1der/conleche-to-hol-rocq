# Cached applications and initial binder runs

Both focused HOL Light runs completed their ordered traces. The trials
exercise overlapping prerequisites, exact exported statements, closure
and absence of hypotheses. They leave the integrated source count at
405 until the combined replay and registration check pass.

| Trial | Completed / planned | Runtime in seconds | Last proof or result |
| --- | ---: | ---: | --- |
| spine1 | 134/145 | 30.37 | IO call simulation |
| spine2 | 134/140 | 22.62 | Argument run without IO body proofs |
| initial1 | 107/107 | 22.72 | Passed both initial binder proofs |
| spine3 | 137/145 | 24.83 | Argument run |
| spine4 | 137/145 | 28.83 | Argument run with competing rewrite equations |
| spine5 | 144/145 | 29.33 | Infer-only body simulation |
| spine6 | 144/145 | 26.06 | Infer-only body simulation |
| spine7 | 144/145 | 25.65 | Zero-fuel contradiction left open |
| spine8 | 145/145 | 27.08 | Passed all ten row 106 proofs |

The row 87 call proof specializes each of the four memo operations
under the infer-only view. The row 106 argument proof consumes the
exact inference and equality calls. Its joins reuse a common fuel
witness. The final application uses the infer-only call simulation
and eliminates a contradictory zero-fuel branch. The two row 108
initial binder proofs supply explicit witnesses. The theorem statements
retain their original assumptions and conclusions.

The [review](review.json) covers 18 command receipts, 28,851 input
hash checks and 45 outputs. The [archive](trials.tar.gz) preserves all
nine trials including the seven failures. Its checker reads the archive
without extraction and also requires the original runtime. From this
directory, with the pinned environment restored, run

```sh
sha256sum -c trials.tar.gz.sha256
python3 -B archive_grade_trials.py --verify . | cmp - review.json
python3 -B regenerate.py | cmp - regenerate.log
```

The [regenerated scripts](regenerate.log) match both successful
trials byte for byte. Reversing the revised tactics recovers the
historical source hashes. All 15 [tests](tests.log) and the
[preflight](preflight.log) passed. The combined run has 46 sources,
288 exports, 102 declarations, four types and 53 commands.
`full_port_complete=false`.
