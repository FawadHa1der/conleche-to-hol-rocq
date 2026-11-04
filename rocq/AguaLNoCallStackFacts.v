(** Call-free stack thresholds use no transitive stack demand, and their
    actual optimized frame fits the checked conservative WF frame bound. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLTemps AguaLActualTemps AguaLAllocationUses AguaLFunctionAllocation
  AguaLFunctionTrees AguaLCompileContext AguaLCompileFunction AguaLTable AguaLCompilerWF AguaLWFReads.
Import X64Words AguaLTemps AguaLActualTemps AguaLAllocationUses AguaLFunctionAllocation
  AguaLFunctionTrees AguaLCompileContext AguaLCompileFunction AguaLTable AguaLCompilerWF AguaLWFReads.
Set Implicit Arguments.
Module AguaLNoCallStackFacts.
Lemma no_call_stack_need stacks s : stmtCalls s=false -> statementNeed stacks s=0%nat.
Proof.
  induction s; cbn [stmtCalls statementNeed]; intro Calls; try reflexivity; try discriminate.
  - apply orb_false_iff in Calls; destruct Calls as [A B]; rewrite (IHs1 A),(IHs2 B); reflexivity.
  - apply orb_false_iff in Calls; destruct Calls as [A B]; rewrite (IHs1 A),(IHs2 B); reflexivity.
  - apply IHs,Calls.
Qed.
Lemma actual_frame_conservative fd : (functionFrame fd<=frameWords fd)%nat.
Proof.
  unfold functionFrame,frameWords; pose proof (@tempsS_conservative (functionAllocation fd) (statementResults (AguaL.body fd)) (AguaL.body fd)); lia.
Qed.
Theorem no_call_threshold_fits p t fd table defaultResults results stacks f :
  functionWF p t fd=true -> stmtCalls (AguaL.body fd)=false ->
  (0<=stackThreshold (functionContext table defaultResults results stacks f fd) (functionFrame fd)<wordModulus)%Z.
Proof.
  intros WF Calls; unfold stackThreshold; cbn [functionContext stackNeed]; rewrite (@no_call_stack_need stacks (AguaL.body fd) Calls).
  pose proof (proj2 (proj2 (@functionWF_parts p t fd WF))) as Bound.
  apply Nat2Z.inj_lt in Bound; rewrite Nat2Z.inj_add,Nat2Z.inj_mul,maxOff_Z in Bound.
  pose proof (actual_frame_conservative fd) as Frame; apply Nat2Z.inj_le in Frame.
  unfold wordModulus; lia.
Qed.
Print Assumptions no_call_threshold_fits.
End AguaLNoCallStackFacts.
