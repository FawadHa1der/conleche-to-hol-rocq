(** A nonconstant scratch write in a live region already returns a
    narrow word by the scratch store analysis. Keep that stronger
    property for view_ls, which copies every word without promoting it. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLAbiLayout AguaLBceFacts AguaLArenaPool AguaLArenaPoolReadback AguaLProtectedArray
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingTempHandles
  AguaLPendingTempListFresh AguaLPendingTempListAfterCells AguaLPendingTempListAfterWrites
  AguaLPendingTempListPiScratch AguaLPendingTempListPiCells AguaLPendingTempListScratchStores.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLAbiLayout AguaLArenaPool AguaLArenaPoolReadback AguaLProtectedArray
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingTempListAfterWrites AguaLPendingTempListPiScratch.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleStartHighCells.
Local Notation P := AguaCheckerSourceProgram.

Local Notation Low := AguaLPendingTempHandles.Low.
Local Notation H := (Tiered 0 true).
Local Notation Inside := AguaLPendingTempListPiCells.Inside.
Local Notation physical := AguaLPendingTempListPiCells.address.
Local Notation high := AguaLPendingTempListPiCells.high.
Local Opaque AguaCheckerSourceProgram abiFuelM W U add set64.
Definition Fit m o n := forall x, Covers o n x -> Low (readWord m H x).
Lemma payload m o n : Inside o n -> (Fit m o n <-> AguaLPendingTempListFresh.Payload m o n).
Proof.
  intro Room. unfold AguaLPendingTempListFresh.Payload,poolWords. change (W 0) with (W (Z.of_nat 0)).
  rewrite pool_words_sequence. split.
  - intro Fit0. apply Forall_forall. intros v InList.
    apply in_map_iff in InList as (j & Same & InRange). subst v. apply in_seq in InRange.
    destruct (physical o n (Z.of_nat j) Room ltac:(lia)) as [Tag Base].
    unfold poolRead. rewrite Tag,high. apply Fit0. unfold Covers. lia.
  - intros All x Hit. set (j := 1099511627776 + U x - U o).
    assert (Limit : 0 <= j < U n) by (unfold j;unfold Covers in Hit;lia).
    destruct (physical o n j Room Limit) as [Tag Base].
    assert (At : poolIndex (add o (W j)) = x).
    { apply U_injective. unfold j in Base |- *. lia. }
    apply (proj1 (Forall_forall _ _) All). apply in_map_iff. exists (Z.to_nat j).
    split;[|apply in_seq;lia]. rewrite Z2Nat.id by lia.
    unfold poolRead. rewrite Tag,high,At. reflexivity.
Qed.
Definition Kept m t := forall i o n, poolTier (poolTop m) = W 1 ->
  Pick m i o n -> Geometry m i o n -> Fit m o n -> Fit t o n.
Lemma stable m t : words t H = words m H -> forall o n, Fit m o n -> Fit t o n.
Proof.
  intros Same o n Width x Hit.
  unfold readWord. rewrite Same. exact (Width x Hit).
Qed.
Lemma store m a i v o n :
  (a = Tiered 0 true -> Covers o n i -> Low v) ->
  Fit m o n -> Fit (set64 m a i v) o n.
Proof.
  intros At Before x Hit. rewrite read_word_set64.
  destruct (tierEq (Tiered 0 true) a && X64Words.eqb i x && bound i (words m a)) eqn:Test;
    [|exact (Before _ Hit)].
  apply andb_true_iff in Test as [Pair _]. apply andb_true_iff in Pair as [Array Eq].
  apply X64Words.eqb_spec in Eq. subst x.
  exact (At (eq_sym (@AguaLBceFacts.tierEq_eq _ _ Array)) Hit).
Qed.

Lemma byte_copy a bs o n len m dst src :
  Fit m o n -> Fit (copy8w m a dst bs src len) o n.
Proof.
  revert m dst src. induction len as [|len IH]; intros m dst src Before;
    [exact Before|].
  cbn [copy8w]. apply IH. apply store;[intros _ _;apply AguaLPendingTempListAfterCells.byte_value|exact Before].
Qed.
Lemma array k c s r t :
  arraySafeb 0 (fun _ => false) c = true ->
  step P (exec P k) c s = Ok (r,t) ->
  Kept (heap s) (heap t).
Proof.
  intros Clean Run. intros i o n _ _ _ Before. refine (stable _ _ _ o n Before).
  exact (exec_array_preserved 0 (fun _ => false) P (Datatypes.S k)
    ltac:(intros fn fd Impossible;discriminate) c s r t Clean Run (Tiered 0 true) eq_refl).
Qed.
Lemma copied k dest di source si n s r t :
  step P (exec P k) (Copy8W dest di source si n) s = Ok (r,t) ->
  Kept (heap s) (heap t).
Proof.
  intro Run. cbn [step] in Run.
  destruct (bind_ok Run) as [a [_ More]]. destruct (bind_ok More) as [x [_ Rest]].
  destruct (bind_ok Rest) as [y [_ Size]]. destruct (bind_ok Size) as [z [_ Done]].
  destruct (blockBound x z (words (heap s) a) && blockBound y z (src8 (heap s) source));
    [|discriminate Done].
  injection Done as Signal Last. subst t.
  intros i o len _ _ _ Fit0. exact (byte_copy a (src8 (heap s) source) o len
    (Z.to_nat (U z)) (heap s) x y Fit0).
Qed.

Section Actual.
Variables input pins : list X64Words.byte.

Local Notation At := (site abiFuelM (loaded input pins)).
Lemma word_step owner k tier j e s r t :
  constant e || writers owner = true ->
  At owner (Datatypes.S k) (St64T 0 tier j e) s ->
  step P (exec P k) (St64T 0 tier j e) s = Ok (r,t) ->
  Kept (heap s) (heap t).
Proof.
  intros Safe Path0 Run. cbn [step] in Run.
  destruct (bind_ok Run) as [u [Tag More]]. destruct (bind_ok More) as [x [Index Rest]].
  destruct (bind_ok Rest) as [v [Value Done]].
  destruct (bound x (words (heap s) (tierA 0 u))) eqn:Slot;[|discriminate Done].
  injection Done as Signal Last. subst t.
  intros i o n Top Was Size Before. refine (store (heap s) (tierA 0 u) x v o n _ Before).
  intros Array Hit. destruct (constant e) eqn:Known.
  - exact (literal _ _ _ Known Value).
  - try rewrite Known in Safe. cbn [orb] in Safe.
    exact (AguaLPendingTempListScratchStores.narrow input pins _ _ _ _ _ _ _ _ _
      Safe Known Path0 Tag Array Index Value
      (AguaLPendingTempListScratchStores.before _ _ _ _ _ Top Size Hit)).
Qed.

Lemma primary owner k c s r t :
  writes owner c = true ->
  At owner (Datatypes.S k) c s ->
  step P (exec P k) c s = Ok (r,t) ->
  Kept (heap s) (heap t).
Proof.
  destruct c as
    [|x e|a j e|a j e|a b|test a b|test a|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros Safe Path0 Run;try match type of Run with
    | step _ _ ?code _ = _ => exact (array k code s r t Safe Run)
    end.
  - destruct a as [|a].
    + exact (word_step _ _ _ _ _ _ _ _ Safe Path0 Run).
    + exact (array k _ _ _ _ Safe Run).
  - exact (copied k _ _ _ _ _ _ _ _ Run).
Qed.

End Actual.
End AguaLPendingRuleStartHighCells.
