# HOL Light replay preparation for rows 287–355

The [source-only preview](preview.json) selected 69 mathematical
sources, 294 exports and 26 declarations. The [runner](../../hol_knot_nat.py)
uses a separate [monitor](../../hol_nat_exit.py). It requires both the
actual row 286 result digest and its independent component review digest.
The [reviewed replay](../hol-rows-198-286-v1/README.md) now supplies both pins.

The [segment](../../hol_knot_nat_segment.py) preserves the earlier
observations, requires the complete POST state before NAT begins
and compares it with the resulting state. It checks abbreviation
snapshots and the [two original equations](../hol-nat-ops-preview-v1/README.md)
before running the ordinary export, declaration and registry checks.
All earlier initializers remain in the bootstrap.

The [35 tests](tests.log) use repository sources and synthetic fixtures.
They exercise all 306 projected predecessor object pairs, check relocation
without mutating the previous recipe and reject changed states, equations,
extra axioms and missing predecessor hashes.
Reproduce the selection from the checkout with
`python3 -B verification/cloud/hol_knot_nat.py --last 355`.

After the row 286 review, set RESULT286 and REV286 from the verified
records. For a full recipe preview pass the three earlier origin pairs,
`--through286 BUILD RESULT286`, `--review-sha256 REV286`, `--last 355`
and a fresh build path. Check the actual observer digest against the
source preview. Review the recipe and run the monitored command in the
same Linux environment. Reconstruct and independently inspect the result
before changing the checked prefix.

No proof job was run. `proof_acceptance=false`, `full_port_complete=false`.
