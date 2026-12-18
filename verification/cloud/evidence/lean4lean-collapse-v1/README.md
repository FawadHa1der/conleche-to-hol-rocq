# Isolated audit of collapse and injectivity

[Audited sources at a60833f06](https://github.com/FawadHa1der/conleche-to-hol-rocq/tree/a60833f06a3686cd6186484bf0c2a0a2a5eba901/verification/cloud/lean4lean/dependent/collapse) · [Manifest](../../lean4lean/dependent/collapse/pins.json) · [Replay](../../lean4lean/dependent/collapse/README.md)

The fresh Linux replay ran from 18:26:40 to 18:29:14 UTC on 2026-12-18.
It includes the isolated proof of all four fields, the declarative
counterexamples, the recursor family, and the equivalence between
one sort typing, Church-selector equality and complete collapse.

* 19 LeanPort and 88 Joint libraries compiled. Each of the 358 named
  assumption queries returned `Closed under the global context`.
* Recursive `coqchk -o` checked all 107 libraries and queried constants.
  It reported no axioms, type-in-type, unsafe recursion or assumed
  positivity. Only the two project namespaces were used.
* There were 1,446 samples with a peak sampled process-tree RSS of
  about 598 MiB. Six imported libraries issued warnings.

Run `python3 -B verification/cloud/evidence/lean4lean-collapse-v1/review.py`
at repository root to check the recorded files and command chain offline.
A fresh kernel replay is a separate operation. Both release flags stay false.

[Receipts and logs](commands.tar.gz) · [Digests](archives.sha256) ·
[Result index](result.json) · [Driver log](fresh-6.log) ·
[Review script](review.py) · [Review output](review.log)
