# Cached call composition, row 95

The [preceding trials](../hol-chained-application-trials-v1/README.md)
exercised two of the five local call proofs. Extending coverage to all
five found a failing first-order search at SOURCE_CACHED_SORT_CALL_SIM.
The repair specializes the weak-head normal form simulation to the observed
sort and next state. It reuses that fuel for ensureSort. The local run
lemma then applies the simulation directly to the observed result.

The [first trial](calls1.log) stopped after six completed statements.
The [second](calls2.log) passed all ten, including five prerequisites,
in 16.27 seconds. The [review](review.json) records both pairs of
compiler and runtime receipts, input and output checks and ordered
markers. The [archive](trials.tar.gz) includes the actual commands,
logs, driver versions and original source selection. All four final
traced cases match their successful generated scripts exactly. See
[diagnostic assembly](assembly.log) and [15 regression tests](regression.log).

## Replaying on a rebuilt switch

The original link and replay commands from the 342-source prefix hashed
two opam records with machine-specific data. [The adapter](../../hol_restore.py)
authenticates the installed bin and lib inventory, then verifies the
historical metadata in memory. Only two extra direct package roots
(dune and ocamlfind) and the 22 camlp-streams installation timestamps
can differ. Restoring the old field values must recover the original
hashes. The historical files and verifier remain unchanged. Only those
two frozen commands use the historical metadata digests. New jobs bind
the real current files and the adapter itself.

The combined [preflight](combined-preflight.log) rechecked 46 sources,
288 exports, 102 declarations, four types and 53 planned commands.
To reproduce from the checkout root after [cold recovery](../linux-cold-rebuild-v1/README.md),
select a build path that does not already exist.

```sh
python3 -B verification/cloud/diagnose_hol_chained.py --case calls --trace --repair
python3 -B verification/cloud/replay_hol_knot.py --build /workspace/.proof-native/hol-linux-knot-65-110-v5
```

The flags above perform preflight only. The 405-source accepted prefix
is unchanged. Combined execution and registration checking remain open.
`full_port_complete=false`.
