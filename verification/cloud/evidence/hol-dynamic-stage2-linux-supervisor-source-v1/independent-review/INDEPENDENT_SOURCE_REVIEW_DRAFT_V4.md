# Independent source review draft v4

This source-only review supersedes the findings status in draft v3 while preserving that draft and every prior source/test/result byte. No operational adapter import, real process/resource/provider inspection, compilation, archive or Git operation occurred.

The reviewed pure supervisor is `3906838f7f3cc88fa629ac0cfb39793958304031ce4e20f9ed91603c79393111`; runtime gates are `b1dfcb1ed454c135df6362851b354b48ef462a88f58214da18a86608ed526dc3`; adapter source is `96209da820c0aaccc49eb08819a164899acdd316db7c081e831b355d64483b0a`. Exact source copies are bound by `reviewed-final-source-pins-v4.json`.

All 46 pure checks pass: 36 core/raw-gate tests, eight reap-pending transitions and two reap-table resource-binding tests. The new complete-table kernel rows with zero group/session/start fields do not become admitted identities; admitted start times remain positive and sessions remain exact.

Eight of ten adapter AST-selected fictional tests pass. They confirm closure of the original publication-after-fault, stale evidence-directory mutation, adopted-wait binding and already-published pending-reap recovery findings. The mutex fault latch, launch-window signal deferral, cleanup journal-error containment and public activation refusal also pass.

Two critical cleanup edges remain in this exact adapter source:

1. The child can have been reaped by its real parent before the parent's exit report is published. The initial cleanup harvest skips the missing report and then kills the parent. The already-observed child status remains unavailable to terminal coverage and the cleanup retry cannot complete.
2. A repeated signal during the retry-finally exception-suite sleep raises `InterruptedError` from the handler. It escapes that retry before cleanup is verified, allowing the local lock handle to unwind while workers may survive.

The exact failures are in `independent-adapter-results-v2b.json` and `independent-adapter-output-v2b.txt`; the source fixture is `test_adapter_source_review_v2b.py`. The earlier v2 run and its missing fictional `require` stub error were retained; v2b corrects that fixture-only omission without modifying the candidate source.

Disposition: **changes required for these two cleanup edges**. Concrete accepted-origin/provider binding and activation remain absent; this review is neither OS integration evidence nor launch/proof/root acceptance. `proof_acceptance=false`; `full_port_complete=false`.
