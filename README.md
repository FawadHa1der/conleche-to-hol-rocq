# ConLeche and ConAgua ports to Rocq and HOL Light

**This repository is under reconstruction. It is not a faithful, completely verified port of the upstream projects yet.** The contradictory HOL interface found in the original revision has been replaced, and the checker now uses a constructed foundation in both proof systems. The existing ConAgua model still does not execute upstream's actual x64 instructions. The [audit](audit/REPORT.md) contains kernel-checked counterexamples and an upstream input comparison.

Sources are pinned in [UPSTREAM.lock.json](UPSTREAM.lock.json). ConAgua vendors a different ConLeche revision from the current standalone ConLeche target; those revisions must not be treated as interchangeable.

## Replacement development

The new HOL foundation derives its operations from the primitive laws of the pinned upstream `ConLeche/SetTheory/Core.lean`. Its premise contains extensionality, pairing, union, power, regularity, replacement, and the Tarski universe chain. Graph laws and universe closure are proved, not additional fields of that premise.

| Module | Implemented and proved |
| --- | --- |
| [set_theory_core.ml](hol-light/set_theory_core.ml) | Empty sets, separation, Kuratowski pairs, the tagged proof point, exact graphs, application, dependent products, graph eta, domain uniqueness, extensionality |
| [set_theory_universe.ml](hol-light/set_theory_universe.ml) | Cantor diagonal argument, replacement/pair/union/power closure, function-space closure, the raw universe tower and cumulativity |
| [set_theory_types.ml](hol-light/set_theory_types.ml) | Strict sets, types, type universes, sort formation, cumulativity, positive-level product closure |
| [set_theory_omega.ml](hol-light/set_theory_omega.ml) | Derived infinity, finite ordinals, injectivity, omega induction, typed recursion and uniqueness |
| [set_theory_quotient.ml](hol-light/set_theory_quotient.ml) | Tagged quotient classes, representatives, soundness, universe formation, lift typing and beta |
| [set_model_ops.ml](hol-light/set_model_ops.ml) | Truth values, the two function-space regimes, introduction, elimination, beta, eta, and agreement of the regimes for typed fibres |
| [core_audit.ml](hol-light/core_audit.ml) | Checks every replacement theorem for hidden hypotheses and checks the exact three standard HOL axioms |

`tg` is the raw Tarski tower; `univ = tyU` is the universe of types. The latter is **not transitive at any level**, as proved by `C_TYU_NOT_TRANSITIVE`. This distinction is essential to replacing the old contradictory interface.

The HOL foundation, including omega/recursion and tagged quotients, currently contains 146 audited proved lemmas, with 72 additional closed checker-interface lemmas. Their statements are conditional on `SetTheoryCore`; they do not assert the existence or consistency of such a set-theoretic structure. They are connected to the current checker capstones through `checker_foundation.ml`. Rocq constructs its `SetTheory` interface in `CoreBridge.v` from `Primitive.v`; `CoreMainTheorem.v` exposes the current checker capstones under those primitive premises and explicit classical meta-logic. Neither bridge constitutes a formal translation certificate from Lean. See [the remaining work](verification/STATUS.md).

## Checking the work

Prerequisites: OCaml, Camlp5, ocamlfind, Zarith, camlp-streams, and Rocq/Coq with its standard library and micromega plugin. The legacy HOL scripts can bootstrap HOL Light; `HOLLIGHT_DIR` selects an existing HOL Light source tree. The recorded test environment is in [audit/evidence/toolchain.txt](audit/evidence/toolchain.txt).

```sh
# All existing module proofs/tests and the replacement HOL foundation:
HOLLIGHT_DIR=/path/to/hol-light ./verify_all.sh --proofs-only

# Only the replacement foundation, after HOL Light has been bootstrapped:
HOLLIGHT_DIR=/path/to/hol-light ./hol-light/verify_core.sh

# Reproduce historical defects against the immutable original revision:
HOLLIGHT_DIR=/path/to/hol-light ./audit/run-findings.sh
```

Without `--proofs-only`, `verify_all.sh` runs the module checks and then exits with status **2** because full-port obligations remain open. A successful module replay does not establish fidelity. Both HOL runners compile the port in fresh temporary directories, without the old shared timestamp-based module cache.

The omega and tagged quotient modules in both proof systems derive additional model operations; they are not yet the installed Nat/Quot declaration blocks. Name components now retain byte lists and the pinned spellings, but the scanner still covers only a restricted language. Their proof scripts establish their own encoded statements; the old end-to-end claims have been withdrawn. Nothing in this branch certifies the real upstream assembly or closes the missing parser, checker, inductive, quotient, or refinement proofs.
