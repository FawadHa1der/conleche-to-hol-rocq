# Stage 2 export comparison stopped at theorem 12

All 31 mathematical units loaded after the cache repairs. The runtime recorded
11 export pairs, then rejected Source_cached_control.SOURCE_CACHED_WITH_EAGER_RUN
as wrong or nonclosed. The full log contains a fatal error and is rejected by
the normal audit. No stage 2 acceptance or final registry review was issued.

The archive preserves the failed command, original quote tables, receipts and
build under hol-linux-stage2-single-v3. The runtime attempt is
20261214T164443-1d86a23cd11042d7bcafd9705da3a75b. For diagnosis only,
the initial 31,626 retained rows had digest
`05e0d8148e7d67f6e1696bfe9f98502037efba6cbd00996cdb0961cb4ab4b3d1`.
The BASELINE section before the first STAGE2_LOADING matched the accepted
Linux342 state using replay_hol_stage2.origin and state_from_log.

HOL warns that it invented type variables immediately before the error.
Its parser uses a process-wide counter. Even identical quotations can give
different names to the single unspecified type. The next run records the
original parse and permits one reversible rename on the expected term in
seven specified comparisons. Every kernel term stays unchanged. The original
comparison, closure and hypothesis checks still run. A second check decodes
the typed terms and reconstructs the rename in both directions. The four
test_hol_stage2_fresh_types tests cover substitution, variable merging,
specialization, changed terms and missing or duplicate records.
