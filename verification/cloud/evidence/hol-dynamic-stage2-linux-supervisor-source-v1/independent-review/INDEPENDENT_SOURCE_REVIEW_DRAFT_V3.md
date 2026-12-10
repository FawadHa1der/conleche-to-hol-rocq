# Independent source review draft v3

Scope: repository source and fictional AST/string fixtures only. No operational module was imported or run. No process, resource, provider, installed toolchain, compiler, artifact, archive or Git observation was performed. These findings confer no launch or proof authority; `proof_acceptance=false` and `full_port_complete=false`.

## Preserved review history

The `reviewed-source-pins-v1.json`, `-v2.json` and `-v3.json` files identify exclusive source copies. Every failing test run and its source remain present.

- Initial pure candidate: 27 fictional tests, 16 failing assertions/subcases, zero errors. Findings included incomplete failure wait coverage, final resource/time omissions, failure retry, sample gaps, reap-table identity bypass, state/audit order, earlier-state substitution, arbitrary ordered35 and partial trailing protocol framing.
- Pure revision v2: 34 fictional tests, 16 failing assertions/subcases, zero errors. Initial major fixes passed. Remaining findings were non-LF separators, nonterminal wait statuses, reap-table identity checks, sampling gaps and the final minimum-headroom metric.
- Pure revision v3: 34 fictional tests passed; 8 additional held-zombie/reap-pending tests passed. The matching source hashes are supervisor `e0b010c6773c7928bb8a2a34635d32bdceb298d1025ddbfd8a5786f6a656d656` and runtime gates `b1dfcb1ed454c135df6362851b354b48ef462a88f58214da18a86608ed526dc3`.
- One subsequent v3 resource-binding regression still fails: `reaped_child` accepts a supplied table with identical lineage/group fields but 2GiB baseline RSS. Bind that table to the most recent complete validated sample (the new reap-pending state permits observing child disappearance before consuming the parent report).

## Operational adapter source review

The exclusive adapter copy has SHA256 `c6a31e9d02e102fc447af4e03526d689a354fd60253e9544a12e2169533072dc`. The public `activate` refusal passes an isolated AST test. Four additional AST-selected tests fail with entirely fictional OS/IO callbacks:

1. `publish` can write an ACK after a monitor fault has already been recorded, because the main loop's earlier fault check is not repeated inside the write boundary.
2. Finalization can append `receipt.json` to a preexisting evidence directory even when exclusive-directory or serial-lock admission refused. Track directory ownership from successful exclusive creation.
3. A newly adopted zombie can be reaped before its exact PID/start identity enters termination-only discovery. Subsequent exact failure coverage then cannot bind the already-disappeared identity.
4. A nested child already reaped after the host ACK but before main-loop consumption of the parent's report is omitted from cleanup wait coverage. Recover pending parent-reap evidence using a failure-only transition.

The snapshot already includes fixes for deterministic preflight before Popen, persistence of successful baseline host-wait evidence, and retrying failed cleanup while an initialized engine and lock remain alive. The uninitialized-engine cleanup fallback still needs the same retained-lock guarantee if that fallback itself raises.

## Controls and disposition

The three controls-v3 source hashes match their supplied lineage JSON. Source inspection finds matching finite ACK/reap filenames and no later object-load queue. This is source inspection, not OCaml elaboration or evidence that the runtime registry behaves as assumed during initializer execution.

Disposition for this draft: **changes required** for the remaining core resource binding and adapter findings. Later review revisions must retain this draft and its failure evidence. Complete concrete accepted-origin/provider binding, OS integration, actual cleanup observations, external supervisor collection and independent proof/root acceptance remain separate and absent.
