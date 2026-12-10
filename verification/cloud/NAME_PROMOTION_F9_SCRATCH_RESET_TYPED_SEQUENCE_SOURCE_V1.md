# F9 typed reset and F8 promotion/reset composition — source candidate

This additive candidate contains two uncompiled Rocq proof scripts. It changes
none of the earlier execution, physical-law, slot, pool, NameStores or F8 proof
sources. Their source reviews are not compiler or kernel acceptance.

`AguaLArenaScratchResetTyped.v` packages the full twelve-clause `NWFAt`, numeric
payload bounds, byte validity, physical `NameStores`, `PoolOK`, and
`NameStringSlices` after a successful literal `scratch_reset(0)`. It consumes
the existing eleven-clause `NPromotionWFAt`; a full initial `NWFAt` can use the
existing `n_promotion_of_full`. Physical `NameStores` never supplies the missing
typed invariant. The proof reuses `n_promotion_drop_full` and the already frozen
physical reset composition, with no new capacity, layout or initial invariant.

Its optional persistent denotation equality covers every persistent typed
handle, including absent ones, because a pure reset retains the persistent
tables. Physical readback uses the initial store's `S(nNodeCount st)` and the
dropped store's own `S(nNodeCount(nDropScratch st))`. It retains
`NStoreNumbersFit`; this is a bound on stored numeric payloads, not global
Nat-to-word key injectivity. No arbitrary raw-word theorem is added: existing
raw-word readback additionally requires `U w < hmodulus`. String byte validity
does not assert a new Lean String correspondence.

`AguaLArenaNamePromotionReset.v` derives `PNActualPost` from the existing
`promote_n_actual_denotes` theorem, then composes the literal reset. Its public
premises retain `PNCode`, `PNContext`, initial liveness, exact reset lookup, and
two separate finite-fuel successful invocation equations. It does not assume
a postcondition callback or establish existence or totality of either call.
The source fuel word `f` is retained as `Z.to_nat(U f)` in the checked result;
neither invocation fuel is equated with it or with a denotation fuel.

The promoted persistent result has the original input's nonempty canonical
meaning after reset. Old persistent-handle sequence preservation is restricted
to handles live in the initial store, as required by `n_promotion_ext_denote`.
A previously absent persistent handle can become the newly promoted result;
the pure fixtures preserve a concrete counterexample to dropping old liveness.

`PNActualPost` in the conclusion describes the historical promotion interval
ending at `middle`. It does not preserve that interval's memo soundness,
`PNContext`, scratch slice keep relation or memo physical representation across
reset. The new final package contains only the stated typed/physical name and
pool properties. Scratch keys are invalidated. `front_reset`, temporary level
reset, other-store invariants, four-store `ArenaD`/`CheckR`, reachable-state and
whole-program proofs remain separate.

The finite fixtures transcribe node-view and optional denotation equations on
bounded acyclic fragments. They exercise reset, promotion-extension semantics,
absent handles, per-state canonical fuels, numeric truncation, closed-scratch
counting and a missing persistent-child-lifetime counterexample. They do not
model full `NWFAt`, physical `NameStores`, actual execution, hash primitives or
the generated checker. The retained corrected physical fixtures are separately
replayed. Source lexical and dependency checks are not Rocq parsing, `coqdep`,
elaboration, recursive kernel audit or proof acceptance.

The two initial source drafts are retained. Before any compiler invocation, a
source review corrected the first draft's incomplete application of the
persistent denotation lemma by introducing the quantified handle and its
persistence premise. No compiler was run. A failed read of an assumed `seal.py`
filename is recorded separately; the actual prior freezer is `freeze_source.py`.
The first pure checker run also failed because the frozen lexical helper masks
quoted strings, so a later literal lookup check could not see `"scratch_reset"`.
The exact failed script and returned terminal output are retained under
`checker-failure-v1/`; the successor checks that literal in the source text.
This correction changes no Rocq source and is not a compiler result.

The closure plan pins repository sources and the four previously retained
generated-source snapshots only. Their presence does not authenticate actual
generated lookup, a current extractor, an installed compiler, a loaded
environment, or a provider. All actual proof gates and `full_port_complete`
remain false pending separate source review and authorized serial compilation,
definition-level correspondence and final recursive audits.
