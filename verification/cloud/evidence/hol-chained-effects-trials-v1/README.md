# Fuel monotonicity and cached results

The [combined replay](../hol-linux-knot-65-110-v6/README.md) stopped
in Source_fuel_run_composition at row 86. The isolated run discharges
the remaining implication in SOURCE_FUEL_MONOTONE_PURE and uses the
induction hypothesis in SOURCE_CACHED_LAMS_OUT_STATE. The first trial
passed 14 statements and reached 1,716,296 search steps in the binary
memo proof before the 120-second limit.

The second trial gives the two memo proofs explicit witnesses for a
cache miss, including the state returned by the body. Both directions
of the equivalences then check without a general search over pairs.
The hit case uses a short propositional proof. The [ordered review](review.json)
records all 33 statements passing in 24.24 seconds. These include
shared prerequisites and selected proofs through row 94. Some structural
memo proofs still need integrated replay.

Verify the [archive](trials.tar.gz) and reproduce the successful
script from this directory with the original Linux inputs available.

```sh
sha256sum -c trials.tar.gz.sha256
python3 -B archive_grade_trials.py --verify . | cmp - review.json
python3 -B regenerate.py | cmp - regenerate.log
```

All [15 tests](tests.log) passed. The [preflight](preflight.log)
validated 46 sources, 288 exports, 102 declarations, four types and
53 commands. The live replay and registration review are pending.
No new prefix credit. `full_port_complete=false`.
