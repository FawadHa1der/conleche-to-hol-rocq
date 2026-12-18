# Selector spectrum and first positive rank

[Audited source revision e6c5c8d82](https://github.com/FawadHa1der/conleche-to-hol-rocq/tree/e6c5c8d82662a26063ecf8c762957d73ba78ab40/verification/cloud/lean4lean/dependent/spectrum) · [Theorems](../../lean4lean/dependent/spectrum/Spectrum.v) · [Replay guide](../../lean4lean/dependent/spectrum/README.md) · [Manifest](../../lean4lean/dependent/spectrum/pins.json)

The fresh isolated build included the structural theorem, the dependent
elimination family, the complete collapse criteria and the new spectrum
theorem. It includes the same sources as the [collapse replay](../lean4lean-collapse-v1/README.md)
plus Spectrum. The counts overlap.

The 110 supervised commands ran from 18:32:21 to 18:35:01 UTC on
2026-12-18. All 19 LeanPort and 89 Joint modules compiled from source.
The 367 named assumption checks all reported closure under the global
context. Recursive `coqchk -o` confirmed all 108 libraries and the queried
constants with no axioms, unsafe recursion, assumed positivity or
type-in-type. Six imported modules emitted warnings. The sampled peak
process-tree RSS was about 598 MiB over 1,504 samples.

To validate the record offline, run
`python3 -B verification/cloud/evidence/lean4lean-spectrum-v1/review.py`
at the repository root. This verifies the archive, command chain, hashes,
limits, samples, queries and kernel log without running the prover.
The proofs concern the pinned Rocq judgments. Both release flags remain false.

[Command archive](commands.tar.gz) · [Digests](archives.sha256) ·
[Result index](result.json) · [Driver log](fresh-7.log) ·
[Review script](review.py) · [Review output](review.log)
