# Worker allocation bound and checker result stores

The [comparison](comparison.json) checks two edited proofs against
the [previous attempt](../agua-worker-first-miss-build-v2/README.md).
Their [earlier sources](initial/) are preserved. The updates keep
the theorem statements, imports, reports and target order fixed.

AguaLPendingRuleRomSpan compiled in 13.558 seconds. The proof of
bigger now supplies the concrete call states for both heaps. The
[partial review](partial.json) verified 1,801 names in 26 closed
commands. The [compiler review](check-origins.log) verified 6,767
successful compiles, including all 6,766 from the previous attempt.
The [archive comparison](verify.json) and [new object capture](new-compiler-outputs.tar.gz.sha256)
retain the diagnostic evidence.

Two proofs failed in the [monitored run](driver-exit.json), blocking
22 modules. X64ReplyStatus passed the last move and jump by proving
them over an arbitrary machine and instantiating it at the last store.
It reached the diagnostic timeout while proving the remaining status
and result conjunction. In record_tail, the worker proof tried to
infer a state from its heap projection before supplying the call site.

Recheck with the pinned Python using `-B` on [compare.py](compare.py),
[reports.py](reports.py) with `--preview`, and [partial.py](partial.py)
at this revision with the original inputs. No recursive audit for these
changes yet. `proof_acceptance=false`, `full_port_complete=false`.
