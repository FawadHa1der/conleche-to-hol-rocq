(** Recover both call-site payload and arithmetic obligations of the local
    simulation from the actual worker visit. Only the two input-reuse cases
    in LiteralSites.Operands, interner children and positive memo misses
    remain for the Effects component of each call. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingWorkerGraphEffects AguaLPendingWorkerInterns AguaLPendingWorkerPoolEntry
  AguaLPendingWorkerPoolVisit AguaLPendingWorkerLimbSites AguaLPendingHighVisit
  AguaLPendingLiteralSites AguaLPendingWorkerArithmetic AguaLPendingLocalCalls.
Import ListNotations X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingLiveEffects.

Module E := AguaLPendingWorkerPoolEntry.
Module L := AguaLPendingLiteralSites.
Module A := AguaLPendingWorkerArithmetic.
Module C := AguaLPendingLocalCalls.

Definition Inputs root fuel args initial base :=
  L.Operands root fuel args initial /\
  AguaLPendingWorkerInterns.Children root fuel args initial /\
  AguaLPendingWorkerGraphEffects.Misses root fuel args initial base.

Lemma at_call root fuel args initial base :
  E.node root -> E.Entry initial ->
  AguaLPendingWorkerLimbSites.Bounds root fuel args initial ->
  Inputs root fuel args initial base ->
  C.Effects root fuel args initial base.
Proof.
  intros Node Entry Bound [_ [Child Memo]].
  destruct (AguaLPendingHighVisit.payloads _ _ _ _ Node Entry Bound
    (A.remainder _ _ _ _ Node Entry Bound)) as [Fits Math].
  exact (conj Child (conj Fits (conj Math Memo))).
Qed.

Theorem both m count last j pc v g k s t f base :
  Ready m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Inputs "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base ->
  Inputs "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base ->
  C.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  C.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Start Event Flow Infer Whnf.
  destruct (AguaLPendingWorkerPoolVisit.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow)
    as [Initial Second].
  destruct (L.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow (proj1 Infer) (proj1 Whnf))
    as [FirstBounds SecondBounds].
  exact (conj (at_call _ _ _ _ _ (proj1 E.roots) Initial FirstBounds Infer)
              (at_call _ _ _ _ _ (proj2 E.roots) Second SecondBounds Whnf)).
Qed.
End AguaLPendingLiveEffects.

Print Assumptions AguaLPendingLiveEffects.at_call AguaLPendingLiveEffects.both.
