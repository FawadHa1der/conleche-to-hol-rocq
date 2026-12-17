# Division and list insertion paths in the pending worker

Keep the [earlier eight targets](../agua-worker-list-parsed-v1/README.md)
and add the division and pi_ls reductions. Follow the two division
loops with the saved value at local 6. Use the concrete capacity
guard and shifted locals at each worker. The second reduction
traces the physical list copy and separates promote_l_pool from
other tier-zero stores.

The conditional `AguaLPendingTempListAfterPiJoin.both` still needs
the reached promote_l reply widths, the initial and caller
invariants and six store owners. These are nat_dec, nat_mad,
pool_copy0, pre_nat_dec, rom_lit and utf8_put.

The [full and incremental plans](comparison.json) agree on 6,102
sources and 81,152 imports. The latter took 0.54 seconds and the
former 8.07 seconds on this attempt. The 38 pending compilations
include all earlier unlaunched high and parser drafts. The sole
candidate origin has 6,064 matching modules. No compilation,
assumption check or kernel review is claimed for these additions.

`proof_acceptance=false`, `full_port_complete=false`.
