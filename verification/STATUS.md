# Port completion status

**Incomplete. Do not use this repository as an end-to-end consistency certificate.**

This file distinguishes newly checked work from the still-unresolved audit findings. It is a work record, not a proof or a completeness claim. The original findings are preserved in [the audit](../audit/REPORT.md); its evidence concerns the original revision recorded in [UPSTREAM.lock.json](../UPSTREAM.lock.json).

## Completed in the replacement HOL foundation

The following modules are kernel-checked independently of `con_leche.ml`, so they cannot silently use its inconsistent `SetTheory` premise:

- `set_theory_core.ml`: the upstream primitive core; empty/separation, ordered pairs, tagged proof point, exact graphs/application, dependent products, extensionality, graph eta, domain uniqueness.
- `set_theory_universe.ml`: Cantor diagonal proof of covered-set closure, image/pair/power/union closure, product closure, the raw tower and cumulativity.
- `set_theory_types.ml`: type/strict universes and sort formation, with a proof that the type universes are non-transitive at every level.
- `set_model_ops.ml`: the two regimes of function spaces and abstraction, with introduction, elimination, beta, eta and regime agreement for typed fibres.

All 106 replacement lemmas are listed in `core_audit.ml`. The audit requires each theorem to have no hidden hypotheses and requires exactly `ETA_AX`, `SELECT_AX`, and `INFINITY_AX` as the global HOL axioms. The explicit `SetTheoryCore` premise remains in the relevant theorem statements. No existence or consistency proof for that premise is claimed.

Reference files at the standalone ConLeche revision in the lock file: `ConLeche/SetTheory/Core.lean`, `Derive/{Empty,Sep,Pair,Pt,Graphs,Universe,Tg,TypeU,Univ}.lean`, and `ConLeche/SetModel/Ops.lean`. These are references for the definitions and arguments, not claims that every declaration in those source files has been ported. In particular, the omega-related portions have not been ported here.

## Remaining obligations

1. **Replace the legacy HOL checker interface and reprove its consumers.** Its `SetTheory` premise is still contradictory. The new foundation is separate and does not repair the old capstones by its mere presence. No implication from the new core to the old impossible interface may be assumed.
2. **Rebuild the Rocq foundation from the primitive upstream assumptions.** Its current class assumes derived laws; the corresponding construction and assumption-strength bridge are absent.
3. **Port the remaining set-model constructions.** Natural numbers/omega, recursion, dependent sums, choice and quotients, fixed points for inductive families/tuples, and their use in the semantic interpretation remain to be connected. The new files do not yet implement a full declaration model.
4. **Replace the restricted parser and names.** Metadata headers, general string names, all record forms, syntax reconstruction and parser refinements must match upstream. The legacy scanner still aliases `False` and `1` and rejects a real accepted upstream fixture.
5. **Complete checker semantics and refinements.** Prelude preparation, pin decoding/validation, reduction and definitional equality, ordinary inductive and quotient checking/interpretation, and cached/uncached correspondence must cover the pinned upstream operations. Interpreting sort-valued declarations as empty is not an implementation of the natural-number or general inductive model.
6. **Port the actual ConAgua execution chain.** Replace high-level phase-call primitives with the real staged checker/compiler and machine semantics, including fixed-width words, memory, calling convention, instruction encoding and execution, and a theorem about the concrete upstream assembly artifact.
7. **Resolve the upstream revision boundary explicitly.** ConAgua vendors older ConLeche and ConRon revisions. A proof about standalone ConLeche HEAD is not automatically a proof about the checker ConAgua compiles.
8. **Prove the correspondence and wire the final certificate.** Definition-level correspondence and capstones must cover both target proof systems and the real byte-input-to-machine-result chain. Differential upstream fixtures and CI kernel replay are necessary additional checks, not substitutes for these proofs.

The list describes known obligations, not an exhaustive mathematical assurance that no other gaps exist.

## Verification commands and evidence

`../verify_all.sh --proofs-only` replays the existing modules plus the new foundation. The default command also runs the checks, but returns exit 2 while the obligations above remain open. This prevents the old success banner from being mistaken for a completed port.

`../hol-light/verify_core.sh` runs the replacement proof chain in a fresh process and temporary build directory. It does not import the legacy checker. `../audit/run-findings.sh` replays the legacy counterexamples; those counterexamples are expected to remain provable until their corresponding implementations are replaced.

Local execution logs are in `logs/`. The original audited revisions and original evidence are retained separately under `../audit/`.
