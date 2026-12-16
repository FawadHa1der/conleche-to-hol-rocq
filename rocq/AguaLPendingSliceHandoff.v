(** Phase-A slice origins. Handoff alone entails every masked bound
    and identifies the exact reachable interner, incoming arguments,
    tier-zero push and index of each live row. The residual premise
    concerns only the tag on those offsets. A zero-length slice at the
    exact boundary is accepted too. CTL[1] = 0 determines the append
    tier, but does not by itself force the offset tier to be zero. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLAbiInitialHeap
  AguaLDriverPhases AguaLPresizeLoaded AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLPendingDriver AguaLPendingScratchPool AguaLPendingWorkerLoaded
  AguaLPendingSliceRows AguaLPendingSliceIntern AguaLPendingSliceTrace
  AguaCheckerTable AguaCheckerSourceProgram AguaCheckerModeCode.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLAbiInitialHeap
  AguaLDriverPhases AguaLPresizeLoaded AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLPendingDriver AguaLPendingScratchPool AguaLPendingWorkerLoaded
  AguaLPendingSliceRows AguaLPendingSliceIntern AguaLPendingSliceTrace.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceHandoff.
Local Opaque AguaCheckerSourceProgram checkerTable W U abiFuelM abiWords abiSz Nat.pow invoke exec.
Definition loaded input pins :=
  setGlobal (initialHeap checkerTable input pins) checkerMode (W 3).
Definition Source input pins := Origin abiFuelM (loaded input pins).
Lemma empty input pins mark : Good mark (loaded input pins).
Proof.
  intros f i o n [Live _].
  assert (Zero : count (layout f) (loaded input pins) (W 0) = W 0).
  { unfold loaded,count,initialHeap,readWord. apply load_heap_zero. }
  rewrite Zero,zero_unsigned in Live. pose proof (U_range i). lia.
Qed.
Theorem origins input pins m n :
  Handoff input pins m n -> Good (Source input pins) m.
Proof.
  intros [Phase _]. unfold phaseA,run in Phase.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram abiFuelM)
    "check_a" [W 0] (State (setGlobal (initialHeap checkerTable input pins) checkerMode (W 3))
      (localsInit []))) as [[vs t]|err] eqn:Run; cbn [bind] in Phase; [|discriminate].
  injection Phase as _ Heap. subst m.
  exact (check_a abiFuelM (State (loaded input pins) (localsInit [])) vs t
    (empty input pins (Source input pins)) Run).
Qed.
Lemma masked input pins f i o len :
  Source input pins f i o len -> U (poolIndex o) + U len <= 1099511627776.
Proof.
  intros (owner & k & outputs & name & args & s & replies & t & writer & prefix &
    _ & _ & _ & _ & _ & _ & Bound & _). exact Bound.
Qed.
Definition LowOffset o len :=
  poolTier o = W 0 \/ (U o = 1099511627776 /\ len = W 0).
Lemma exact_bound o len :
  U (poolIndex o) + U len <= 1099511627776 ->
  (LowOffset o len <-> U o + U len <= 1099511627776).
Proof.
  intro Mask. unfold LowOffset.
  pose proof (U_range o). pose proof (U_range len).
  split.
  - intros [Tier|[Edge Empty]].
    + apply (f_equal U) in Tier. rewrite pool_tier_unsigned,zero_unsigned in Tier.
      rewrite pool_index_unsigned in Mask.
      pose proof (Z.div_mod (U o) 1099511627776 ltac:(lia)). lia.
    + rewrite Empty,zero_unsigned. lia.
  - intro Bound. destruct (Z.eq_dec (U o) 1099511627776) as [Edge|Inside].
    + right. split; [exact Edge|]. apply U_injective. rewrite zero_unsigned. lia.
    + left. apply U_injective. rewrite pool_tier_unsigned,zero_unsigned.
      apply Z.div_small. lia.
Qed.

(** The premise includes both the live handoff row and the exact
    successful insertion. No assumption is needed for scratch writes,
    failed executions, probe hits, or transient inactive records. *)
Definition Offsets input pins m :=
  forall f i o len, Pick m f i o len -> Source input pins f i o len -> LowOffset o len.
Theorem rows input pins m n :
  Handoff input pins m n -> Offsets input pins m -> LowRows m.
Proof.
  intros Hand Tags.
  assert (All : forall f i, U i < U (count (layout f) m (W 0)) ->
    U (field (layout f) m (W 0) i (startCol f)) +
    U (field (layout f) m (W 0) i (sizeCol f)) <= 1099511627776).
  { intros f i Live.
    assert (Row : Pick m f i (field (layout f) m (W 0) i (startCol f))
      (field (layout f) m (W 0) i (sizeCol f))) by exact (conj Live (conj eq_refl eq_refl)).
    pose proof (origins _ _ _ _ Hand _ _ _ _ Row) as Src.
    exact (proj1 (exact_bound _ _ (masked _ _ _ _ _ _ Src)) (Tags _ _ _ _ Row Src)). }
  exact (conj (All Nstr) (conj (All Ls) (All Lit))).
Qed.
Theorem ready input pins m n :
  Handoff input pins m n -> Offsets input pins m -> Ready m.
Proof.
  intros Hand Tags. exact (AguaLPendingWorkerLoaded.ready _ _ _ _ Hand (rows _ _ _ _ Hand Tags)).
Qed.
Theorem offending input pins m n f i o len :
  Handoff input pins m n -> Pick m f i o len ->
  1099511627776 < U o + U len ->
  Source input pins f i o len /\
  U (poolIndex o) + U len <= 1099511627776 /\ poolTier o <> W 0.
Proof.
  intros Hand Row Bad. pose proof (origins _ _ _ _ Hand _ _ _ _ Row) as Src.
  pose proof (masked _ _ _ _ _ _ Src) as Bound.
  split; [exact Src|]. split; [exact Bound|]. intro Zero.
  pose proof (proj1 (exact_bound _ _ Bound) (or_introl Zero)). lia.
Qed.
End AguaLPendingSliceHandoff.
Print Assumptions AguaLPendingSliceHandoff.origins AguaLPendingSliceHandoff.masked
  AguaLPendingSliceHandoff.rows AguaLPendingSliceHandoff.ready AguaLPendingSliceHandoff.offending.
