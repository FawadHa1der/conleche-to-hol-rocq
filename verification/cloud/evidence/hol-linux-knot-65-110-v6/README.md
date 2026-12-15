# Combined HOL replay through the fuel monotonicity proofs

[Attempt six](build.tar.gz) used the HOL proofs and runner from
`d11553618`. All 52 preparation commands passed. The replay passed
the previous failure at row 76, the indexed class readers and the
refinement units. All five statements in row 85 were reported.
Source_fuel_run_composition at row 86 then raised
`TAC_PROOF: Unsolved goals`. No theorem name was emitted for the
failure. The runtime command exited 2 after 462.78 seconds with
386,580,480 bytes of sampled peak group RSS.

The [receipt review](failed-review.json) reconstructed all 53 commands,
including the hash of the previous 31,626-row prefix, and verified
the load order and diagnostic. The [archive checksum](build.tar.gz.sha256)
uses a path relative to the repository root. With the original sources
and Linux inputs available, run `python3 -B review_failed.py | cmp - failed-review.json`
from this directory to repeat the checks.

No registration or additional prefix credit is claimed. The reviewed
Linux prefix remains at 405 sources. `full_port_complete=false`.
