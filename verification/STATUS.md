# Port completion status

**Incomplete. Do not use this repository as an end-to-end consistency certificate.**

This file distinguishes newly checked work from the still-unresolved audit findings. It is a work record, not a proof or a completeness claim. The original findings are preserved in [the audit](../audit/REPORT.md); its evidence concerns the original revision recorded in [UPSTREAM.lock.json](../UPSTREAM.lock.json).

## Completed foundation construction and connection

The following foundation modules are kernel-checked before `con_leche.ml`. The checker now imports the constructed interface, whose sole set-theoretic premise is the primitive core:

- `set_theory_core.ml`: the upstream primitive core; empty/separation, ordered pairs, tagged proof point, exact graphs/application, dependent products, extensionality, graph eta, domain uniqueness.
- `set_theory_universe.ml`: Cantor diagonal proof of covered-set closure, image/pair/power/union closure, product closure, the raw tower and cumulativity.
- `set_theory_types.ml`: type/strict universes and sort formation, with a proof that the type universes are non-transitive at every level.
- `set_model_ops.ml`: the two regimes of function spaces and abstraction, with introduction, elimination, beta, eta and regime agreement for typed fibres.

The replacement lemmas are listed in `core_audit.ml` and the value/family/sum/tuple/graph-recursion registries it includes. The audit requires each theorem to have no hidden hypotheses and requires exactly `ETA_AX`, `SELECT_AX`, and `INFINITY_AX` as the global HOL axioms. The explicit `SetTheoryCore` premise remains in the relevant theorem statements. No existence or consistency proof for that premise is claimed.

Reference files at the standalone ConLeche revision in the lock file: `ConLeche/SetTheory/Core.lean`, `Derive/{Empty,Sep,Pair,Pt,Graphs,Universe,Tg,TypeU,Univ}.lean`, and `ConLeche/SetModel/Ops.lean`. These are references for the definitions and arguments, not claims that every declaration in those source files has been ported. `set_theory_omega.ml` and Rocq `Omega.v` derive omega, finite-ordinal naming/injectivity, and typed recursion. `set_theory_quotient.ml` and Rocq `Quotient.v` derive tagged quotient classes, representatives, universe closure and quotient lift beta/typing.

## Current implementation progress

- **Nat values and declaration interpretation:** `NatModel.v` and `set_model_nat.ml` prove strictness/universe membership of omega, successor typing, dependent recursor typing, and the zero/recursive-successor computation laws. `NatInstall.v` now constructs the complete four-constant Rocq environment model and both ordinary/cached declaration paths install it. `BasisSyntax.v` records the complete upstream raw Nat and Quot blocks, and `BuiltinInterpretation.v` proves the Nat values inhabit their actual de Bruijn signatures. Constructor-directed reduction remains open. HOL complete Nat installation is in progress; its former already denotes omega.
- **All five Quot values:** Rocq `Quotient.v` and HOL `set_model_quot.ml` prove typing of the type former, constructor, lift, induction and soundness values, including the six-argument lift/constructor computation law. Rocq `QuotSignatures.v` checks all five actual signatures; `QuotInterpretation.v` connects them to these values; `QuotInstall.v` constructs their model through both declaration paths. Installation requires the exact pinned Eq former and stores the computed constructor-parameter counts. HOL full installation and both systems' genuine iota rules remain open.
- **Families and recursion:** Rocq `Family.v`, `Tuple.v`, `Sigma.v`, `GraphRec.v`, and their HOL modules derive set-valued least fixed points, simultaneous induction, dependent pairs, choice and graph recursion. `GraphRec` constructs its graph from an explicit kit; generation and verification of that kit for accepted inductives remain necessary. Rocq `Access.v`, `AccessReadings.v`, `AccessNested.v`, `AccessGroups.v`, and `AccessParamGroup.v` prove accessibility, closure, nested least-fixed-point accessibility and group laws. Their tree-choice, support-choice and function-extensionality premises are explicit metatheory parameters, separate from primitive set laws. HOL accessibility closure is checked; its remaining reading/nested/group layers are still required.
- **Complete Rocq record frontend:** `ScanTypes.v`, `Scan.v`, `ExportC.v`, `ScanTests.v`, and `ExportCapstone.v` implement the full record grammar/reconstruction and connect it to the current checker. Tests include every line of the real 108-record `ind_empty_idx.ndjson` fixture. Loop termination/fuel independence, lookup-table preservation, and the connected model/False capstones are checked. This does not yet prove full upstream scanner correspondence or acceptance by a faithful full checker. The HOL full scanner/reconstruction and 26 regression cases now have checked model-existence and parsed-False rejection theorems; formal cross-language scanner equivalence is still required. HOL's new False theorem starts from the successful parsed declaration list; the Rocq theorem also connects a byte-record False predicate to parsing.
- **Universe comparison:** `LevelCompare.v` ports upstream's option-valued, fuel-bounded algorithm, with recursive soundness and exact zero-test proofs. Its parameter substitution preserves unlisted parameters. The Rocq kernel and checker now use the full comparator's positive verdict (including nontrivial max/imax comparisons). The old bool checker interface still maps comparison exhaustion to rejection; preserving exact error kinds is outstanding. Its legacy substitution still replaces unlisted parameters by zero; replacing that path requires corresponding semantic invariant changes. HOL general comparison remains incomplete.
- **Actual assembly:** `verification/x64/verify.sh` checks the fixed-width, byte-memory machine, every parsed line of the exact upstream `checker.s`, the real `ca_start` small-region decline path, memory operations, and binary-operation lowering. These component theorems do not yet connect successful/failed full checker execution to the staged source semantics. The old ConAgua model remains explicitly abstract.

## Checker bridges

- **Connect the HOL checker foundation.** `checker_foundation.ml` constructs every derived operation/law, proves agreement with the primitive constructions and audits the closed interface theorems. Its `SetTheory` premise is equivalent to `SetTheoryCore` on the wrapped primitive structure. The current checker and ConAgua abstract-machine dependents replay using it.
- **Construct the Rocq foundation.** `Primitive.v` derives the laws from the upstream primitive fields. `CoreBridge.v` supplies the existing class, and `CoreMainTheorem.v` specializes the current checker capstones to it. Classical decision and choice on the meta-type are explicit parameters; no existence or consistency proof of the primitive laws is claimed.

## Remaining obligations

1. **Complete set-model interpretation and installation.** Finish the remaining HOL accessibility/nested-positive closure, the remaining built-in value towers, and the constructor/recursor interpretation generated from accepted inductive blocks. Finish HOL Nat/Quot installation and connect both systems to real iota reduction. The new foundation files do not yet implement a full declaration model.
2. **Finish frontend correspondence in both systems.** Complete the remaining HOL byte-record bridge and prove the scanner/record correspondence against the pinned upstream versions, including errors and declined inputs. The legacy template scanner is not the full frontend; the new Rocq full-record path has separate capstones.
3. **Complete checker semantics and refinements.** Prelude preparation, pin decoding/validation, reduction and definitional equality, ordinary inductive and quotient checking/interpretation, and cached/uncached correspondence must cover the pinned upstream operations. Interpreting sort-valued declarations as empty is not an implementation of the natural-number or general inductive model.
4. **Port the actual ConAgua execution chain.** Replace high-level phase-call primitives with the real staged checker/compiler and machine semantics, including fixed-width words, memory, calling convention, instruction encoding and execution, and a theorem about the concrete upstream assembly artifact.
5. **Resolve the upstream revision boundary explicitly.** ConAgua vendors older ConLeche and ConRon revisions. A proof about standalone ConLeche HEAD is not automatically a proof about the checker ConAgua compiles.
6. **Prove the correspondence and wire the final certificate.** Definition-level correspondence and capstones must cover both target proof systems and the real byte-input-to-machine-result chain. Differential upstream fixtures and CI kernel replay are necessary additional checks, not substitutes for these proofs.

The list describes known obligations, not an exhaustive mathematical assurance that no other gaps exist.

## Verification commands and evidence

`../verify_all.sh --proofs-only` replays the existing modules plus the new foundation. The default command also runs the checks, but returns exit 2 while the obligations above remain open. This prevents the old success banner from being mistaken for a completed port.

`../hol-light/verify_core.sh` runs the replacement proof chain in a fresh process and temporary build directory. It checks the primitive foundation and the constructed checker interface, without importing the checker implementation. `../audit/run-findings.sh` replays the historical counterexamples against the original Git revision, not against repaired current sources.

Local execution logs are in `logs/`. The original audited revisions and original evidence are retained separately under `../audit/`.
