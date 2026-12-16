(** Use the operands derived from the actual ordered visit. The remaining
    local effect inputs are the interner children and level memo misses. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingWorkerGraphEffects AguaLPendingWorkerInterns AguaLPendingWorkerPoolEntry
  AguaLPendingWorkerPoolVisit AguaLPendingWorkerLimbSites AguaLPendingHighVisit
  AguaLPendingLiteralSites AguaLPendingWorkerArithmetic AguaLPendingLocalCalls
  AguaLPendingLiveEffects AguaLPendingOperandSites.
Import ListNotations X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingOrderedEffects.

Module C := AguaLPendingLocalCalls.

Definition Inputs root fuel args initial base :=
  AguaLPendingWorkerInterns.Children root fuel args initial /\
  AguaLPendingWorkerGraphEffects.Misses root fuel args initial base.

Theorem both m count last j pc v g k s t f base :
  Ready m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Inputs "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base ->
  Inputs "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base ->
  C.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  C.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Start Event Flow Infer Whnf.
  destruct (AguaLPendingOperandSites.observed _ _ _ _ _ _ _ _ _ _ _ Start Event Flow)
    as [First Second].
  exact (AguaLPendingLiveEffects.both _ _ _ _ _ _ _ _ _ _ _ base Start Event Flow
           (conj First Infer) (conj Second Whnf)).
Qed.
End AguaLPendingOrderedEffects.
Print Assumptions AguaLPendingOrderedEffects.both.
