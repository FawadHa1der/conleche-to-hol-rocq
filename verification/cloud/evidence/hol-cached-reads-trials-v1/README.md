# Cached constant reads and effects

The first [isolated run](diagnostics.tar.gz) reached the depth limit
while proving SOURCE_CACHED_TYPE_AT_READBACK. An option split had
discarded the lookup equation needed by the proof. The repair retains
the cache, environment and rule lookup equations. Splitting a constant
constructor also substitutes into hypotheses, so the proof can extract
the rule list from the environment result.

On the retry all six proofs for types, values and rules in rows 92
and 97 completed. Both runs used the original 327 prerequisite blocks.
The harness checks closed theorems against the archived quotations.
The reversible source mapping recovers the pinned files and preserves
the original statements. The archive contains both source snapshots,
native build inputs and outputs, command logs and receipts.

```sh
python3 -B verification/cloud/diagnose_hol_cached_reads.py --trace --execute
```

These diagnostics have no registration or combined replay credit.
The accepted prefix stays at 405. `full_port_complete=false`.
