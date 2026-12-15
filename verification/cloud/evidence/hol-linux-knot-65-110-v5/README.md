# Combined HOL Light replay through the indexed worker definitions

This [attempt](build.tar.gz) ran with the proofs and driver at
`8b35d4eb3`. All 52 preparation commands passed. The live replay loaded
the memo lanes that stopped the preceding run, then reached
Source_split_view at row 76. It exited 2 after 447.90 seconds with
`solve_goal: Too deep`. Its sampled peak group RSS was 386,486,272
bytes. The 405-source reviewed prefix stays unchanged.

The [failure review](failed-review.json) verifies all 53 command receipts.
The [review script](review_failed.py) uses the original repository state,
staged build, pinned Linux tools and predecessor artifacts. It checks
the successful preparation commands, then verifies the failed command
against the regenerated job, raw request, actual inputs and evidence
digests. Its final checks compare the baseline prefix, loading order and
error. The failure log does not identify an individual theorem. The
only general search in this module occurs in SOURCE_SPLIT_PREFIX_EXACT.

The [archive](build.tar.gz) preserves all staged files, compiler results,
the raw log, samples and receipts. Verify the [checksum](build.tar.gz.sha256)
from the repository root. This failed run provides no new mathematical
or registration credit. `full_port_complete=false`.
