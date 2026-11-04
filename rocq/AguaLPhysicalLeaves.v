(** Physical continuation contracts for all actual scalar command leaves.
    Every proof applies the checked exact command theorem, with physical
    inputs projected from one concrete FramedState. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64Hoare X64BranchHoare AguaL AguaLBce AguaLTemps AguaLCompileContext AguaLCompileStmt AguaLCompilerWF
  AguaLCompilerState AguaLEvaluationState AguaLEvalStore AguaLPhysicalLayout AguaLFramedState AguaLStatementPost AguaLPhysicalNormal
  AguaLPhysicalAssignmentState AguaLPhysicalByteState AguaLPhysicalWordState AguaLPhysicalTierState AguaLPhysicalPackedState AguaLPhysicalGlobalState.
Import ListNotations X64Hoare X64BranchHoare AguaLBce AguaLTemps AguaLCompileContext AguaLCompileStmt AguaLCompilerWF
  AguaLCompilerState AguaLEvaluationState AguaLEvalStore AguaLPhysicalLayout AguaLFramedState AguaLStatementPost AguaLPhysicalNormal
  AguaLPhysicalAssignmentState AguaLPhysicalByteState AguaLPhysicalWordState AguaLPhysicalTierState AguaLPhysicalPackedState AguaLPhysicalGlobalState.
Set Implicit Arguments.
Module AguaLPhysicalLeaves.
Ltac framed_input State := first [assumption|exact (framed_memory State)|exact (framed_projection State)|exact (framed_table State)|
  exact (framed_bounds State)|exact (framed_locals_fit State)|exact (framed_temps_fit State)|exact (framed_slots_fit State)|
  exact (evaluation_locals (framed_evaluation State))|exact (evaluation_allocation (framed_evaluation State))|
  exact (framed_control State)|exact (evaluation_cache (framed_evaluation State))|exact (compiler_flow (framed_compiler State))].
Theorem physical_skip G c path p fuel l d F budget : FramedState G c l d F budget -> PhysicalNormal G c path p fuel l d F budget AguaL.Skip.
Proof.
  intro State; split; [reflexivity|]; cbn [compileS]; eapply triple_weaken with (P:=fun u=>u=d) (Q:=fun u=>u=d);
    [intros u Eq; exact Eq| |apply triple_nil].
  intros u Eq; subst u; split; [|apply spost_refl].
  replace (withFacts c (postF (boundsFacts c) AguaL.Skip)) with c by (destruct c; cbn [boundsFacts postF withFacts]; destruct boundsFacts0; reflexivity).
  exact State.
Qed.
Theorem physical_assign G c path p fuel l d F budget x e : LayoutOk G -> FramedState G c l d F budget ->
  stmtWF p (localsCount c) (layoutTable G) (AguaL.Assign x e)=true -> (tempsE e<=budget)%nat ->
  PhysicalNormal G c path p fuel l d F budget (AguaL.Assign x e).
Proof.
  intros L State WF Bound; apply physical_normal_of_leaf; [exact State|].
  apply physical_assign_state; framed_input State.
Qed.
Theorem physical_byte G c path p fuel l d F budget a i e : LayoutOk G -> FramedState G c l d F budget ->
  stmtWF p (localsCount c) (layoutTable G) (AguaL.St8 a i e)=true -> (tempsE (pairExpr i e)<=budget)%nat ->
  PhysicalNormal G c path p fuel l d F budget (AguaL.St8 a i e).
Proof.
  intros L State WF Bound; apply physical_normal_of_leaf; [exact State|].
  apply physical_st8_state; framed_input State.
Qed.
Theorem physical_word G c path p fuel l d F budget a i e : LayoutOk G -> FramedState G c l d F budget ->
  stmtWF p (localsCount c) (layoutTable G) (AguaL.St64 a i e)=true -> (tempsE (pairExpr i e)<=budget)%nat ->
  PhysicalNormal G c path p fuel l d F budget (AguaL.St64 a i e).
Proof.
  intros L State WF Bound; apply physical_normal_of_leaf; [exact State|].
  apply physical_st64_state; framed_input State.
Qed.
Theorem physical_tier G c path p fuel l d F budget a tier i e : LayoutOk G -> FramedState G c l d F budget ->
  stmtWF p (localsCount c) (layoutTable G) (AguaL.St64T a tier i e)=true -> (tempsE (pairExpr i e)<=budget)%nat ->
  PhysicalNormal G c path p fuel l d F budget (AguaL.St64T a tier i e).
Proof.
  intros L State WF Bound; apply physical_normal_of_leaf; [exact State|].
  apply physical_st64t_state; framed_input State.
Qed.
Theorem physical_packed G c path p fuel l d F budget a tier i e : LayoutOk G -> FramedState G c l d F budget ->
  stmtWF p (localsCount c) (layoutTable G) (AguaL.St32T a tier i e)=true -> (tempsE (pairExpr i e)<=budget)%nat ->
  PhysicalNormal G c path p fuel l d F budget (AguaL.St32T a tier i e).
Proof.
  intros L State WF Bound; apply physical_normal_of_leaf; [exact State|].
  apply physical_st32t_state; framed_input State.
Qed.
Theorem physical_global G c path p fuel l d F budget g e : LayoutOk G -> FramedState G c l d F budget ->
  stmtWF p (localsCount c) (layoutTable G) (AguaL.GSet g e)=true -> (tempsE e<=budget)%nat ->
  PhysicalNormal G c path p fuel l d F budget (AguaL.GSet g e).
Proof.
  intros L State WF Bound; apply physical_normal_of_leaf; [exact State|].
  assert (Correct:=@physical_gset_state G c path p fuel l d F budget g e L (framed_memory State) (framed_projection State)
    (framed_table State) (framed_bounds State) (framed_locals_fit State) (framed_temps_fit State) (framed_slots_fit State)
    (evaluation_locals (framed_evaluation State)) (evaluation_allocation (framed_evaluation State))
    (evaluation_cache (framed_evaluation State)) (compiler_flow (framed_compiler State)) WF Bound).
  unfold PhysicalLeaf; destruct (AguaL.step p (AguaL.exec p fuel) (AguaL.GSet g e) l) as [[signal last]|err]; [|exact Correct].
  destruct Correct as [Signal Correct]; split; [exact Signal|]. eapply triple_weaken; [intros u Eq; exact Eq| |exact Correct].
  intros u [Memory [Post Compiler]]; auto.
Qed.
Print Assumptions physical_assign.
Print Assumptions physical_tier.
Print Assumptions physical_global.
End AguaLPhysicalLeaves.
