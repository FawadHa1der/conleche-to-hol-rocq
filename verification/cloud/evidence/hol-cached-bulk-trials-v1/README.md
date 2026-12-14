# Cached and pure bulk traversal proofs

[Four isolated trials](diagnostics.tar.gz) cover the lambda and Pi leaf
and step statements in rows 99, 100 and 102. The first two runs reached
the search depth limit in SOURCE_CACHED_PIS_LEAF_RUN. The third passed
the six cached proofs and the pure lambda mirror, then reached the same
limit in SOURCE_BULK_PIS_LEAF_RUN. The final run passed all eight.

The fixes substitute constructor cases into the hypotheses as well as
the goals. The two reverse Pi implications use the infer and weak head
normal form witnesses already supplied by their premises. The changes
are reversible against the archived source hashes. The harness compares
the closed results with the archived quotations.

```sh
python3 -B verification/cloud/diagnose_hol_cached_bulk.py --execute --trace --mirrors
python3 -B -m unittest discover -s verification/cloud -p 'test_hol_knot*.py' -v
```

[All seven source and replay tests](tests.log) passed. The 65–110
preflight still reports 46 sources, 288 exports, 102 declarations, four
types and 53 commands. These results give no combined registration or
replay credit. `full_port_complete=false`.
