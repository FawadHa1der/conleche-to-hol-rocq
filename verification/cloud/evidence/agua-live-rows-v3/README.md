# Scratch row reads and arithmetic guards

The [previous run](../agua-live-rows-v2/README.md) supplies 6,812
compiler results. This selection adds an explicit import of the
unsigned zero lemma and names the tier argument at both literal
validity checks. The slice proof separates the two guard branches and
qualifies the single-writer predicate to avoid the scratch pool lemma.

The [delta](delta.json) is relative to the [shared plan](../agua-output-report-v1/delta.json).
See the [first diagnostic](../agua-live-rows-v1/README.md) for expansion.
`full_port_complete=false`.

The [run](driver.log) compiled 18 modules, including the complete
phase A cursor coverage, the two arithmetic return cases and the CLI
output theorem. On a mapped main execution the latter retains a
possible installation conflict, failed source worker or source success
when the modeled output accepts. This does not exclude either failure.

The [origin pass](check-origins.log) verified 6,830 compiles. The
[archive](verify.json) preserves the failure to unfold invoke in
WorkerInternerViews and ten blocked dependents. The [retry](../agua-live-rows-v4/README.md)
makes the reduction explicit. No recursive audit credit.
