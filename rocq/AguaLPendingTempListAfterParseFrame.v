(** A parser loop can advance its byte cursor or append one value.
    The invariant tracks the exact prefix at the current tier and
    index. Only the successful checked write needs a capacity fact. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPool AguaLArenaSlots AguaLArenaWriteRecordValue
  AguaLProtectedArray AguaLFrontUniversePutCode AguaLPendingExprRows
  AguaLPendingPinReadLevel AguaLPendingTempHandles AguaLPendingTempListAfterRomCopy
  AguaLPendingTempListAfterColumn AguaLPendingTempListAfterLevelGet
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPool AguaLArenaSlots AguaLArenaWriteRecordValue
  AguaLProtectedArray AguaLFrontUniversePutCode AguaLPendingTempHandles
  AguaLPendingTempListAfterRomCopy AguaLPendingTempListAfterColumn.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterParseFrame.
Local Notation P := AguaCheckerSourceProgram.
Definition helper f := existsb (String.eqb f)
  ["num_end";"pre_num_end";"skip_digits";"pre_skip_digits";
   "read_nat";"pre_read_nat";"level_get";"lsp_find"].
Lemma pool : ArrayClosed 0 helper P.
Proof. apply array_program_closed. vm_compute. reflexivity. Qed.
Lemma sparse : ArrayClosed 73 helper P.
Proof. apply array_program_closed. vm_compute. reflexivity. Qed.
Definition Held s :=
  locals s 8 = poolTier (locals s 2) /\ locals s 9 = poolIndex (locals s 2) /\
  Column (heap s) /\ Prefix (heap s) (locals s 2) (locals s 3).
Definition Reply r t := match r with
  | Normal => Held t
  | Broke => False
  | Returned vs => exists o n, vs = [o;n] /\ Prefix (heap t) o n
  end.
Local Opaque AguaCheckerSourceProgram exec invoke U W add set64 bound.
Lemma extend m top i x :
  Prefix m top i -> Low x ->
  bound (add (poolIndex top) i) (words m (tierA 0 (poolTier top))) = true ->
  Prefix (write m top i x) top (add i (W 1)).
Proof.
  intros Before Small Slot j Hit.
  assert (Upper : U (add i (W 1)) <= U i + 1).
  { rewrite add_unsigned,one_unsigned. apply Z.mod_le;[pose proof (U_range i);lia|unfold wordModulus;lia]. }
  destruct (Z.eq_dec (U i) (U j)) as [Same|Other].
  - apply U_injective in Same. subst j. unfold write.
    rewrite read_word_here by exact Slot. exact Small.
  - unfold write. rewrite read_word_set64.
    match goal with
    | |- Low (if ?b then _ else _) => destruct b;[exact Small|apply Before;lia]
    end.
Qed.
Lemma temporary s x v : (x = 1%nat \/ x = 4%nat \/ x = 5%nat \/ x = 6%nat \/ x = 7%nat) ->
  Held s -> Held (setLoc s x v).
Proof. intros [->|[->|[->|[->| ->]]]] Good;exact Good. Qed.
Lemma called k x f args s t :
  helper f = true -> (x = 5%nat \/ x = 6%nat \/ x = 7%nat) ->
  Held s -> step P (exec P k) (Call [x] f args) s = Ok (Normal,t) -> Held t.
Proof.
  intros Allowed Index Before Run.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (xs & values & u & _ & Call & End). subst t.
  cbn [setLocs]. apply temporary;[right;right;exact Index|].
  destruct Before as (Tier & Base & Start & Written).
  unfold Held. rewrite (@invoke_locals _ _ _ _ _ _ _ Call).
  split;[exact Tier|]. split;[exact Base|]. split.
  - apply (AguaLPendingTempListAfterColumn.frame (heap s));[|exact Start].
    exact (call_array_preserved _ _ _ _ _ _ _ _ _ sparse Allowed Call (tier0 73) eq_refl).
  - intros j Hit. unfold readWord.
    rewrite (call_array_preserved _ _ _ _ _ _ _ _ _ pool Allowed Call
      (tierA 0 (poolTier (locals s 2))) eq_refl). exact (Written j Hit).
Qed.
Lemma get k args s t :
  Held s -> step P (exec P k) (Call [7%nat] "level_get" args) s = Ok (Normal,t) ->
  Held t /\ Low (locals t 7).
Proof.
  intros Good Run. split.
  - exact (called k 7%nat "level_get" args s t eq_refl (or_intror (or_intror eq_refl)) Good Run).
  - destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
      as (xs & values & u & _ & Call & End). subst t.
    exact (AguaLPendingTempListAfterLevelGet.read _ _ _ _ _ (proj1 (proj2 (proj2 Good))) Call).
Qed.
Lemma finish k s r t :
  Held s -> step P (exec P k) universePutFinish s = Ok (r,t) -> Reply r t.
Proof.
  intros (_ & _ & _ & Written) Run. unfold universePutFinish in Run.
  cbn [step evalE evalArgs bind] in Run.
  destruct (bound (W 0) (words (heap s) (tier0 1)));cbn [bind] in Run;[|discriminate].
  injection Run as Flag End. subst r t.
  exists (locals s 2),(locals s 3). split;[reflexivity|].
  intros j Hit. cbn [heap setHeap]. rewrite read_word_set64_other by discriminate.
  exact (Written j Hit).
Qed.
Lemma append k s r t :
  Held s -> Low (locals s 7) ->
  step P (exec P k) universePutAppend s = Ok (r,t) -> Reply r t.
Proof.
  intros (Tier & Base & Start & Written) Small Run.
  unfold universePutAppend in Run.
  destruct (AguaLPendingExprRows.guard _ _ _ _ _ _ Run) as [_ Tail].
  cbn [step evalE evalBin bind] in Tail. rewrite Tier,Base in Tail.
  destruct (bound (add (poolIndex (locals s 2)) (locals s 3))
    (words (heap s) (tierA 0 (poolTier (locals s 2))))) eqn:Slot;
    cbn [bind] in Tail;[|discriminate].
  injection Tail as Flag End. subst r t.
  cbn [Reply Held setHeap heap setLoc locals Nat.eqb].
  split;[exact Tier|]. split;[exact Base|]. split.
  - intro i. rewrite read_word_set64_other by discriminate. exact (Start i).
  - exact (extend _ _ _ _ Written Small Slot).
Qed.
End AguaLPendingTempListAfterParseFrame.
Print Assumptions AguaLPendingTempListAfterParseFrame.called
  AguaLPendingTempListAfterParseFrame.get AguaLPendingTempListAfterParseFrame.finish
  AguaLPendingTempListAfterParseFrame.append.
