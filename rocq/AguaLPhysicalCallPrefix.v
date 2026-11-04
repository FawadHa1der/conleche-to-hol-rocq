(** Real argument evaluation followed by real fuel accounting, including
    partial argument failures and the zero-counter ca_exhausted branch. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64BranchHoare AguaL AguaLCompileContext AguaLCompilerWF AguaLCompilerFuel
  AguaLGenContract AguaLCallArguments AguaLCallFuel AguaLTightCallArguments AguaLFuelCommand AguaLPhysicalLayout AguaLFramedState AguaLStatementPost
  AguaLFramedFuel AguaLPhysicalCallPreparation.
Import X64Words X64 X64Hoare X64Frames X64BranchHoare AguaLCompileContext AguaLCompilerWF AguaLCompilerFuel
  AguaLGenContract AguaLCallArguments AguaLCallFuel AguaLTightCallArguments AguaLFuelCommand AguaLPhysicalLayout AguaLFramedState AguaLStatementPost
  AguaLFramedFuel AguaLPhysicalCallPreparation.
Set Implicit Arguments.
Module AguaLPhysicalCallPrefix.
Theorem physical_call_prefix G c l d F budget args vs : LayoutOk G -> FramedState G c l d F budget ->
  allocation c=nil -> tierVariable c=None -> forallb (exprWF (localsCount c) (layoutTable G)) args=true ->
  (callArgumentTemps args<=budget)%nat -> AguaL.evalArgs args l=AguaL.Ok vs -> (0<U (regs d R14))%Z ->
  Triple (callPrefix c args) (fun u=>u=d)
    (fun u=>CallValues c args u vs /\ FramedState G c l u F budget /\ SPost G F d u /\
      U (regs u R14)=(U (regs d R14)-1)%Z).
Proof.
  intros L State Alloc Tier WF Bound Run Fuel.
  pose proof (@physical_call_preparation G c l d F budget args L State Alloc Tier WF Bound) as Prepared; rewrite Run in Prepared.
  unfold callPrefix; eapply triple_bind; [exact Prepared|].
  intros mid [Values [Next [Post SameFuel]]].
  assert (Positive:(0<U (regs mid R14))%Z) by (rewrite SameFuel; exact Fuel).
  eapply triple_weaken with (Q:=fun u=>u=burned mid); [intros u Eq; exact Eq| |apply burnFuel_positive,Positive].
  intros u Eq; subst u; split; [apply callValues_burned,Values|split; [apply framed_burned; [exact Next|exact Positive]|split]].
  - eapply spost_trans; [exact Post|apply burned_spost,Positive].
  - rewrite burned_positive_value,SameFuel; [reflexivity|exact Positive].
Qed.
Theorem physical_call_prefix_exhausted G c l d F budget args vs : LayoutOk G -> FramedState G c l d F budget ->
  allocation c=nil -> tierVariable c=None -> forallb (exprWF (localsCount c) (layoutTable G)) args=true ->
  (callArgumentTemps args<=budget)%nat -> AguaL.evalArgs args l=AguaL.Ok vs -> U (regs d R14)=0%Z ->
  BranchTriple (callPrefix c args) "ca_exhausted"%string true (fun u=>u=d) (fun u=>GPost G (frameTop d F) d u).
Proof.
  intros L State Alloc Tier WF Bound Run Fuel.
  pose proof (@physical_call_preparation G c l d F budget args L State Alloc Tier WF Bound) as Prepared; rewrite Run in Prepared.
  unfold callPrefix; eapply triple_branch_bind; [exact Prepared|].
  intros mid [Values [Next [Post SameFuel]]].
  eapply branch_weaken; [intros u Eq; exact Eq| |apply (@burnFuel_zero_post G (frameTop mid F) mid); rewrite SameFuel; exact Fuel].
  intros u Failed; eapply spost_trans_g; [exact Post|exact Failed].
Qed.
Theorem physical_call_prefix_error G c l d F budget args err : LayoutOk G -> FramedState G c l d F budget ->
  allocation c=nil -> tierVariable c=None -> forallb (exprWF (localsCount c) (layoutTable G)) args=true ->
  (callArgumentTemps args<=budget)%nat -> AguaL.evalArgs args l=AguaL.Error err ->
  err=AguaL.OutOfBounds /\ BranchTriple (callPrefix c args) "ca_error"%string true (fun u=>u=d)
    (fun u=>FramedState G c l u F budget /\ GPost G (frameTop d F) d u).
Proof.
  intros L State Alloc Tier WF Bound Run.
  pose proof (@physical_call_preparation G c l d F budget args L State Alloc Tier WF Bound) as Prepared; rewrite Run in Prepared.
  destruct Prepared as [Error Exit]; split; [exact Error|].
  intros prog h k u K Code Eq Continue; eapply Exit; [eapply segment_app_left; exact Code|exact Eq|exact Continue].
Qed.
Print Assumptions physical_call_prefix.
Print Assumptions physical_call_prefix_exhausted.
Print Assumptions physical_call_prefix_error.
End AguaLPhysicalCallPrefix.
