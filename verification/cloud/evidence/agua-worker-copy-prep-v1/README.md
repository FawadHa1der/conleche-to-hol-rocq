# Temporary handles and the x64 reader before the string copy

This provisional selection has two roots and 3,979 modules with
51,432 imports. All 3,956 previously compiled sources match the
[joint compiler build](../agua-worker-reader-joined-v1/README.md).
The driver checks both coqdep passes and every origin it uses. Expand
[delta.json](delta.json) as for [the first diagnostic](../agua-ordered-effects-v1/README.md).

The ten worker modules address the temporary reads in the infer and
whnf calls. The joint theorem is conditional on reached substitution
inputs, lookup-vector bounds and guarded successor widths, as well as
the existing worker and initial table hypotheses.

The thirteen x64 modules target the arena checks and address preparation
before the string copy. See the [arena comparison](compare-arena.log)
and [copy preparation comparison](compare-copy.log). A single contiguous
image and placement premise covers the four code blocks from offsets
279 through 706. No copy or subsequent intern operation follows from
this stage.

These are source checks. `proof_acceptance=false`, `full_port_complete=false`.
