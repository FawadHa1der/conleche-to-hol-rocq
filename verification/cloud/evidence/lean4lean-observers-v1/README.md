# Dependent observers and applications audit

[Audited sources at 8c6a8aed9](https://github.com/FawadHa1der/conleche-to-hol-rocq/tree/8c6a8aed95c590e903a3c30b9d055f9a5148140d/verification/cloud/lean4lean/dependent) · [Results and scope](../../lean4lean/dependent/README.md) · [Manifest](../../lean4lean/dependent/pins.json) · [Driver](../../lean4lean/dependent/check.py)

On 2026-12-18 the supervised Linux build compiled 360 libraries from
source in a fresh directory. There were 65 LeanPort, 26 ConLeche and
269 Joint modules. The driver checked the input digests, the pinned
toolchain and the receipt chain. The run used a dependency sort, 360
individual compilations and one recursive `coqchk -o` over every target.

* All 1,116 named `Print Assumptions` queries in Joint printed
  `Closed under the global context`. Each target was found in the
  kernel log, including names inside nested modules.
* All 360 libraries passed recursive checking. The kernel reported
  predicative Set, rewrite rules disabled and empty lists for axioms,
  assumed positivity, unsafe recursion and type-in-type.
* The commands ran from 18:09:19 to 18:20:46 UTC. The sampled peak
  process-tree RSS was 1,383.33 MiB over 6,280 samples. Sixteen warnings
  in imported files concerned large numerals, import spelling, default
  extraction directories and reused notation. There were no Joint warnings.

For an offline consistency review run the following at the repository root.

```sh
python3 -B verification/cloud/evidence/lean4lean-observers-v1/review.py
```

The [reviewer](review.py) verifies archive hashes, receipts, samples,
command inputs and outputs, queried names and the kernel summary.
This is an integrity check of the record. An independent replay requires
the source trees and pinned toolchain described in the [guide](../../lean4lean/dependent/README.md).

[Command archive](commands.tar.gz) · [Digests](archives.sha256) ·
[Result index](result.json) · [Build log](fresh-5.log) · [Review output](review.log) ·
[Isolated structural proof](../lean4lean-injectivity-v1/README.md)

This audit covers exactly the manifest at the linked revision, including
`EliminationWitness.v`. Check explicit hypotheses of the statements,
particularly model, environment, context and fuel requirements. This
research does not establish release acceptance or change either port flag.
