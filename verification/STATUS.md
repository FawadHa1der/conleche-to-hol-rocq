# Port completion status

**Incomplete. Do not use this repository as an end-to-end consistency certificate.**

This file distinguishes newly checked work from the still-unresolved audit findings. It is a work record, not a proof or a completeness claim. The original findings are preserved in [the audit](../audit/REPORT.md); its evidence concerns the original revision recorded in [UPSTREAM.lock.json](../UPSTREAM.lock.json).

## Completed foundation construction and connection

The following foundation modules are kernel-checked before `con_leche.ml`. The checker now imports the constructed interface, whose sole set-theoretic premise is the primitive core:

- `set_theory_core.ml`: the upstream primitive core; empty/separation, ordered pairs, tagged proof point, exact graphs/application, dependent products, extensionality, graph eta, domain uniqueness.
- `set_theory_universe.ml`: Cantor diagonal proof of covered-set closure, image/pair/power/union closure, product closure, the raw tower and cumulativity.
- `set_theory_types.ml`: type/strict universes and sort formation, with a proof that the type universes are non-transitive at every level.
- `set_model_ops.ml`: the two regimes of function spaces and abstraction, with introduction, elimination, beta, eta and regime agreement for typed fibres.

All 146 replacement lemmas are listed in `core_audit.ml`. The audit requires each theorem to have no hidden hypotheses and requires exactly `ETA_AX`, `SELECT_AX`, and `INFINITY_AX` as the global HOL axioms. The explicit `SetTheoryCore` premise remains in the relevant theorem statements. No existence or consistency proof for that premise is claimed.

Reference files at the standalone ConLeche revision in the lock file: `ConLeche/SetTheory/Core.lean`, `Derive/{Empty,Sep,Pair,Pt,Graphs,Universe,Tg,TypeU,Univ}.lean`, and `ConLeche/SetModel/Ops.lean`. These are references for the definitions and arguments, not claims that every declaration in those source files has been ported. The new `set_theory_omega.ml` and Rocq `Omega.v` derive omega, finite-ordinal naming/injectivity, and typed recursion. `set_theory_quotient.ml` and Rocq `Quotient.v` additionally derive tagged quotient classes, representatives, universe closure and quotient lift beta/typing. The declaration interpreter has not yet been migrated to these operators.

## Checker bridges

- **Connect the HOL checker foundation.** `checker_foundation.ml` constructs every derived operation/law, proves agreement with the primitive constructions and checks 72 closed interface theorems. Its `SetTheory` premise is equivalent to `SetTheoryCore` on the wrapped primitive structure. The current checker and ConAgua abstract-machine dependents replay using it.
- **Construct the Rocq foundation.** `Primitive.v` derives the laws from the upstream primitive fields. `CoreBridge.v` supplies the existing class, and `CoreMainTheorem.v` specializes the current checker capstones to it. Classical decision and choice on the meta-type are explicit parameters; no existence or consistency proof of the primitive laws is claimed.

## Remaining obligations

1. **Port the remaining set-model constructions.** The new omega/recursion and tagged quotient constructions remain to be connected to declaration interpretation. Dependent sums, choice, and the full family/tuple fixed-point development remain to be finished. The new files do not yet implement a full declaration model.
2. **Replace the restricted parser and names.** Metadata headers, general string names, all record forms, syntax reconstruction and parser refinements must match upstream. The `False`/`1` alias and leading-zero string collapse are fixed in both systems, and pinned names use their real UTF-8 components. Rocq constant reconstruction now resolves nonempty universe-index lists. Full JSON string decoding/validation and the record grammar are still absent; the real accepted upstream fixture is still rejected.
3. **Complete checker semantics and refinements.** Prelude preparation, pin decoding/validation, reduction and definitional equality, ordinary inductive and quotient checking/interpretation, and cached/uncached correspondence must cover the pinned upstream operations. Interpreting sort-valued declarations as empty is not an implementation of the natural-number or general inductive model.
4. **Port the actual ConAgua execution chain.** Replace high-level phase-call primitives with the real staged checker/compiler and machine semantics, including fixed-width words, memory, calling convention, instruction encoding and execution, and a theorem about the concrete upstream assembly artifact.
5. **Resolve the upstream revision boundary explicitly.** ConAgua vendors older ConLeche and ConRon revisions. A proof about standalone ConLeche HEAD is not automatically a proof about the checker ConAgua compiles.
6. **Prove the correspondence and wire the final certificate.** Definition-level correspondence and capstones must cover both target proof systems and the real byte-input-to-machine-result chain. Differential upstream fixtures and CI kernel replay are necessary additional checks, not substitutes for these proofs.

The list describes known obligations, not an exhaustive mathematical assurance that no other gaps exist.

## Verification commands and evidence

`../verify_all.sh --proofs-only` replays the existing modules plus the new foundation. The default command also runs the checks, but returns exit 2 while the obligations above remain open. This prevents the old success banner from being mistaken for a completed port.

`../hol-light/verify_core.sh` runs the replacement proof chain in a fresh process and temporary build directory. It checks the primitive foundation and the constructed checker interface, without importing the checker implementation. `../audit/run-findings.sh` replays the historical counterexamples against the original Git revision, not against repaired current sources.

Local execution logs are in `logs/`. The original audited revisions and original evidence are retained separately under `../audit/`.
