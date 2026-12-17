# Full replay through the export observer

The [58-slot diagnostic](../hol-choice-through-reduce-v1/README.md)
passed. The full replay ran the production version with the grouped
row 153 proof. All 56 mathematical source units loaded, followed by
the export observer. Its trace includes all 320 export events and
16 declaration events. At declaration 17 the observer rejected
`Source_cached_comparison_lists.SOURCE_CACHED_LIFT_FUELED` with
`unexpected free head`. The original recursive quotation contains
the parameter `site` in both clauses. The observer expected a single
free variable for the hidden head. No final registry audit was issued.

The [review](review_failed.py) reconstructed the [failure](diagnosis.json),
including all 23 command receipts, 3,245 input paths, the prior trace
and the partial events. The last command ran for 628.095 seconds and
exited 2. The [driver](verify-driver.log) exited 1. The [archive](build.tar.gz)
was compared to disk and [hashed](build.tar.gz.sha256). No registration
or correspondence credit follows from these events. The accepted
prefix remains at row 110.

To reproduce the failure review, verify the archive sidecar and run
`python3 -B verification/cloud/evidence/hol-rows-111-166-v6/review_failed.py`
with this source revision and the original Linux builds in place.

`proof_acceptance=false`, `full_port_complete=false`.
