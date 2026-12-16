# Scratch row reads and arithmetic guards

The [previous run](../agua-live-rows-v2/README.md) supplies 6,812
compiler results. This selection adds an explicit import of the
unsigned zero lemma and names the tier argument at both literal
validity checks. The slice proof separates the two guard branches and
qualifies the single-writer predicate to avoid the scratch pool lemma.

The [delta](delta.json) is relative to the [shared plan](../agua-output-report-v1/delta.json).
See the [first diagnostic](../agua-live-rows-v1/README.md) for expansion.
`full_port_complete=false`.
