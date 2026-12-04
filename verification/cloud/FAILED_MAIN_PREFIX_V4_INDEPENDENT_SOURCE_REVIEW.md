# Independent review of the V4 dependency-order correction

The V4 source change corrects the recorded execution 53314 failure without changing the historical prefix. The retained sort log contains exactly 1,713 unique modules and satisfies all 19,485 imports in the frozen plan. Its valid topological order differs from the historical full-sort prefix at 1,320 positions. That V3 execution remains failed: its only command was the successful dependency sort, and neither fresh adjacency nor recursive kernel ran.

The common validator still delegates token, exact membership, duplicate and dependency-order checks to the unchanged pinned `parse_sort` and `validate_order`. It removes only the additional equality to the historical tie order. The producer stores the actual parsed list as `coqdep_sort_order`; this field remains null if parsing fails. A later failure may retain the observed list, but cannot publish a successful kernel result.

The common completed-command replay derives the order again from the exact receipt-bound raw log. The producer compares that replay with its observed list before publishing success. The completed auditor constructs the entire expected result from the replay, including the order, and rejects both missing and altered claims. Its second replay compares both the kernel summary and order again before reporting. The sorted list is descriptive execution evidence; it never changes historical plan order, the completed boundary, frontier targets, compile/reuse provenance, input order or command arguments.

Independent normalized AST comparison found only the three intended semantic function changes: common `verify_commands`, producer `execute`, and auditor `verify_completed`. Forty-three other definitions and all other module statements are unchanged after explicit V4 source path, schema and source-hash substitutions. This includes command construction, resource limits, runtime guards, snapshot and alias checks, archive predicates, inventory checks, source plans and original lineage verification. Original V3 source bytes and the runner remain pinned unchanged. The origin schema remains V2, while new generation identities use V4 and require fresh preparation.

Four independent synthetic behavioral probes passed with collected exit code zero:

- Invalid sort output retains a null order and stops before adjacency.
- Failed adjacency retains the parsed order and stops before kernel execution.
- The producer rejects disagreement between its observed order and completed replay.
- The completed auditor rejects disagreement introduced only in its second replay, while an unchanged subsequent replay succeeds.

These probes use the existing fake-only guards against process creation, proof jobs, locks and reads from native builds, `/proc`, or cgroup state. All object, tool, archive and receipt bytes used by them are temporary synthetic test data. The independent source checker uses AST parsing without importing candidate modules. No actual proof tools, live generation, toolchain, archive payload, process state or resource state were accessed during this source review.

The author also supplies the exact retained 1,713-module plan/log fixture and ordering tests. The final machine-readable independent report binds the author's frozen source and terminal test evidence separately from the four independent probes. Earlier author fixture or invocation failures remain preserved and are not proof failures.

This is source review only. It authorizes no actual launch, retry, certificate, future origin consumer or correspondence claim. Fresh preparation, actual dependency and kernel execution, complete audit and root scheduling decisions remain separate. Proof acceptance, origin usability and `full_port_complete` remain false.
