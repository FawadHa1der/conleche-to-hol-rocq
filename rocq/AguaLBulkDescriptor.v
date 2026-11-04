(** Plain and tier-selected bulk descriptors are derived from the actual
    mask/shift/add prefix and the adjacent descriptor-table layout. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame AguaL AguaLCompilerLeaf
  AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLHeapView AguaLTier AguaLGenObserve
  AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks AguaLBulkOperands AguaLBulkTier.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame AguaLCompilerLeaf
  AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLHeapView AguaLTier AguaLGenObserve
  AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks AguaLBulkOperands AguaLBulkTier.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLBulkDescriptor.
Definition WarrInput c a d selected := match a with
  | AguaL.Plain a=>selected=AguaL.tier0 a
  | AguaL.Tier a e=>exists v,selected=AguaL.tierA a v /\ isBlockOperand e=true /\ Ready (leafContext (exprContext c)) e d v end.
Lemma block_ready_frame c e d t v A : AllocationGood c -> isBlockOperand e=true ->
  (forall r,A r->scratch r) -> RegFrame A d t -> Ready (leafContext (exprContext c)) e d v ->
  Ready (leafContext (exprContext c)) e t v.
Proof.
  intros Good WF Sub Frame Value; destruct (@block_operand_exists c e WF) as [o O].
  exists o; split; [apply simpleOp_operand,O|].
  assert (Op : opnd c e=o) by (unfold opnd; rewrite O; reflexivity).
  rewrite <-Op,(operand_regFrame (opnd c e) Frame); [apply block_operand_value; assumption|].
  eapply operandFree_mono; [exact Sub|apply block_operand_scratch_free,Good].
Qed.
Lemma warr_input_frame c a d t selected A : AllocationGood c -> (forall r,A r->scratch r) ->
  RegFrame A d t -> WarrInput c a d selected -> WarrInput c a t selected.
Proof.
  intros Good Sub Frame; destruct a; cbn [WarrInput]; [auto|].
  intros [v [Eq [WF Value]]]; exists v; split; [exact Eq|split; [exact WF|]].
  eapply block_ready_frame; eauto.
Qed.
Definition WarrAdjacent a (f:AguaL.tiered->Z) := match a with
  | AguaL.Plain _=>True | AguaL.Tier a _=>f (AguaL.Tiered a true)=f (AguaL.tier0 a)+8 end.
Definition WarrLayout c a := match a with AguaL.Plain _=>True | AguaL.Tier a _=>TierLayout (exprContext c) a end.
Lemma warr_length_adjacent c a : WarrLayout c a -> WarrAdjacent a (wordsLength (exprContext c)).
Proof. destruct a; [auto|intro L; exact (tierLengthAdjacent L)]. Qed.
Lemma warr_base_adjacent c a : WarrLayout c a -> WarrAdjacent a (wordsBase (exprContext c)).
Proof. destruct a; [auto|intro L; exact (tierBaseAdjacent L)]. Qed.
Definition WarrDescriptor c r a d selected t := RegFrame (oneReg r) d t /\
  forall f:AguaL.tiered->Z, WarrAdjacent a f ->
    addr t (slot (snd (warrDesc c r a)) (f (AguaL.tier0 (warrArray a))))=descriptor d (f selected).
Lemma shifted_descriptor_address d t r a v f :
  f (AguaL.Tiered a true)=f (AguaL.tier0 a)+8 -> regs t r=tierDescriptor d v ->
  addr t (slot r (f (AguaL.tier0 a)))=descriptor d (f (AguaL.tierA a v)).
Proof.
  intros Adj Value; rewrite (@tier_offset f a v Adj).
  unfold descriptor,slot,addr; cbn [base index displacement]; rewrite Value.
  rewrite !Z.add_0_r. unfold tierDescriptor. rewrite U_W,W_add_mod.
  apply (f_equal W). rewrite <-Z.add_assoc,(Z.add_comm (8*U (tierBit v)) (f (AguaL.tier0 a))); reflexivity.
Qed.
Theorem warrDesc_correct c r a d selected : r<>R15 -> WarrInput c a d selected ->
  Triple (fst (warrDesc c r a)) (fun t=>t=d) (fun t=>WarrDescriptor c r a d selected t).
Proof.
  intros Reserved Input; destruct a as [a|a e].
  - unfold WarrInput in Input; subst selected; cbn [warrDesc fst].
    eapply triple_weaken with (Q:=fun t=>t=d); [intros t Eq; exact Eq| |apply triple_nil].
    intros t Eq; subst t; split; [apply rf_refl|intros f Adj; reflexivity].
  - destruct Input as [v [Eq [WF Value]]]; subst selected.
    eapply triple_weaken; [intros t Eq; exact Eq| |exact (@warrDesc_tier_correct c r a e d v Reserved WF Value)].
    intros t Result; split; [exact (rv_frame Result)|].
    intros f Adj; eapply shifted_descriptor_address; [exact Adj|exact (rv_value Result)].
Qed.
Print Assumptions warrDesc_correct.
End AguaLBulkDescriptor.
