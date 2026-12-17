# Loaded level lookups, parser writes and reservation guards

Keep the five [earlier worker targets](../agua-worker-list-high-v1/README.md).
Add the reservation guard, the dense and sparse level_get return
and the parser reduction. The source proof follows the lsp_put
path and column copies during rehash. It uses the loaded path
and actual return of level_get to justify writes by the two level
list parsers. The reservation proof treats iw_pool and name_rec_i.

The conditional `AguaLPendingTempListAfterParsed.both` leaves pi_ls
as the only insertion producer. The ten remaining store owners
are div_add, div_shl1, div_sub, nat_dec, nat_mad, pool_copy0,
pre_nat_dec, promote_l_pool, rom_lit and utf8_put. Initial worker
invariants and the caller and installation obligations remain.

The [two planners](compare.py) agree on [6,088 sources and
80,709 imports](comparison.json). The 24 new modules include the
ten from the unlaunched earlier selection. Use the verified
[worker origin](../agua-worker-list-stores-v2/README.md) for reuse.
Reproduce from this commit with

```sh
python3 -B verification/cloud/evidence/agua-worker-list-parsed-v1/compare.py
```

No compiler or recursive check has run for this extension.
`proof_acceptance=false`, `full_port_complete=false`.
