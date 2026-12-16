(** Transfer the caller-specific proofs to every reached intern_lit.
    Only the two explicit cases where an arithmetic wrapper reuses
    an input need an old-slice premise. No read preservation is assumed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLPendingLqPath AguaLPendingScratchPool
  AguaLPendingHighRows AguaLPendingLiteralWrappers AguaLPendingLiteralBodies
  AguaCheckerSourceProgram AguaLPendingWorkerPoolEntry AguaLPendingHighLeaves
  AguaLPendingLiteralSweep AguaLPendingLiteralDiv AguaLPendingLiteralGcd AguaLPendingLiteralSpecial
  AguaLPendingWorkerLimbSites AguaLPendingTailSites AguaLPendingWorkerPoolVisit
  AguaLIwReset AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder.
Import ListNotations X64Words AguaL AguaLPendingLqPath AguaLPendingScratchPool
  AguaLPendingHighRows AguaLPendingLiteralWrappers AguaLPendingLiteralBodies.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingLiteralSites.
Local Notation P := AguaCheckerSourceProgram.

Module E := AguaLPendingWorkerPoolEntry.
Module Y := AguaLPendingHighLeaves.
Module L := AguaLPendingWorkerLimbSites.
Local Opaque AguaCheckerSourceProgram exec invoke run W U.

Definition AtFuel n c s := match n with O => True | Datatypes.S k => Scoped k c s end.
Section Root.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Definition Operands :=
  forall owner k outputs f args s values,
    site owner (Datatypes.S (Datatypes.S k)) (Call outputs f args) s ->
    evalArgs args s = Ok values ->
    Reused f (State (heap s) (localsInit values)).
Hypothesis RootNode : E.node root.
Hypothesis Entry : E.Entry initial.
Hypothesis Outside : caller root = false.
Hypothesis Inputs : Operands.

Lemma call owner k outputs f args s values fd :
  site owner (Datatypes.S (Datatypes.S k)) (Call outputs f args) s ->
  evalArgs args s = Ok values -> lookup P f = Some fd ->
  Scoped k (body fd) (State (heap s) (localsInit values)).
Proof.
  intros Path Args Lookup. destruct (caller f) eqn:Allowed.
  - pose proof (C.path _ _ _ _ _ _ _ _ RootNode Entry Path) as At.
    inversion At as [c' s' Quiet|c' s' Safe Start|]; subst.
    + cbn [C.quiet] in Quiet. rewrite (visible _ Allowed) in Quiet. discriminate.
    + exact (scoped f fd k (State (heap s) (localsInit values)) Allowed Lookup Start (Inputs _ _ _ _ _ _ _ Path Args)).
  - destruct (E.path _ _ _ _ _ _ _ _ RootNode Entry Path) as [Safe _].
    cbn [W.safe] in Safe. apply andb_true_iff in Safe as [A _].
    apply andb_true_iff in A as [_ Good].
    exact (usual _ _ _ (closed _ checked _ _ Lookup Good Allowed)).
Qed.

Lemma path owner n c s : site owner n c s -> AtFuel n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Cond|owner k test a s Path IH Cond
    |owner k test a s mid Path IH Cond Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - unfold AtFuel. destruct fuel as [|k]; [exact I|].
    exact (usual _ _ _ (closed _ checked _ _ Lookup (proj1 RootNode) Outside)).
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix).
  - destruct value; [exact (proj1 IH)|exact (proj2 IH)].
  - exact (usual k a s IH).
  - destruct k; [exact I|exact IH].
  - destruct k as [|j]; [exact I|].
    exact (call _ _ _ _ _ _ _ _ Path Args Lookup).
Qed.

Theorem offsets : Y.Offsets root fuel actual initial.
Proof.
  intros owner k outputs args s o n replies t Path Args Call.
  exact (path _ _ _ _ Path _ Args eq_refl).
Qed.
End Root.

Import AguaLIwReset AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder.
Theorem both m count last j pc v g k s t f :
  Ready m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Operands "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) ->
  Operands "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) ->
  L.Bounds "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) /\
  L.Bounds "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f).
Proof.
  intros Start Event Flow Infer Whnf.
  destruct (AguaLPendingWorkerPoolVisit.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow)
    as [Initial Second].
  exact (AguaLPendingTailSites.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow
    (offsets _ _ _ _ (proj1 E.roots) Initial eq_refl Infer)
    (offsets _ _ _ _ (proj2 E.roots) Second eq_refl Whnf)).
Qed.
End AguaLPendingLiteralSites.

Print Assumptions
  AguaLPendingLiteralSweep.loops_good
  AguaLPendingLiteralDiv.divmod
  AguaLPendingLiteralGcd.gcd
  AguaLPendingLiteralWrappers.result
  AguaLPendingLiteralSpecial.predecessor
  AguaLPendingLiteralSpecial.rom
  AguaLPendingLiteralBodies.checked
  AguaLPendingLiteralSites.offsets
  AguaLPendingLiteralSites.both.
