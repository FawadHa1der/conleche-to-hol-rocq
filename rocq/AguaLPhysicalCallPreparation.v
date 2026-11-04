(** Complete real prepareCall success/error refinement from WF and the
    shared caller state, preserving exact optimized temporary budgets. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64Hoare X64Ownership X64BranchHoare X64FullExit AguaL AguaLCompileContext AguaLCompilerWF
  AguaLCompilerState AguaLCallFuel AguaLCallArguments AguaLTightCallArguments AguaLWFCallInputs AguaLCallArgumentErrorFrames AguaLArgsErrors
  AguaLPhysicalLayout AguaLFramedState AguaLStatementPost AguaLPhysicalCallArgumentState.
Import X64 X64Hoare X64Ownership X64BranchHoare X64FullExit AguaLCompileContext AguaLCompilerWF
  AguaLCompilerState AguaLCallFuel AguaLCallArguments AguaLTightCallArguments AguaLWFCallInputs AguaLCallArgumentErrorFrames AguaLArgsErrors
  AguaLPhysicalLayout AguaLFramedState AguaLStatementPost AguaLPhysicalCallArgumentState.
Set Implicit Arguments.
Module AguaLPhysicalCallPreparation.
Theorem physical_call_preparation G c l d F budget args : LayoutOk G -> FramedState G c l d F budget ->
  allocation c=nil -> tierVariable c=None -> forallb (exprWF (localsCount c) (layoutTable G)) args=true ->
  (callArgumentTemps args<=budget)%nat ->
  match AguaL.evalArgs args l with
  | AguaL.Ok vs=>Triple (prepareCall c args) (fun u=>u=d)
      (fun u=>CallValues c args u vs /\ FramedState G c l u F budget /\ SPost G F d u /\ regs u R14=regs d R14)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ BranchTriple (prepareCall c args) "ca_error"%string true (fun u=>u=d)
      (fun u=>FramedState G c l u F budget /\ GPost G (frameTop d F) d u)
  end.
Proof.
  intros L State Alloc Tier WF Bound.
  pose proof (@compiler_call_args_pre c _ _ l d args budget (framed_compiler State) Alloc Tier WF Bound) as Pre.
  destruct (AguaL.evalArgs args l) as [vs|err] eqn:Run.
  - pose proof (@prepare_call_tight c _ l d args vs budget Run Pre) as Correct.
    eapply triple_weaken; [intros u Eq; exact Eq| |exact (@triple_keeps _ _ _ d eq_refl Correct)].
    intros u [Args Keep]; split; [exact (tight_arguments_values Args)|].
    destruct (@call_arguments_state G c l d u F budget args L State Alloc Tier Bound (tight_arguments_frame Args) Keep) as [Next Post].
    split; [exact Next|split; [exact Post|]].
    apply (X64FullFrame.X64FullFrame.full_regs (tight_arguments_frame Args)),call_args_fuel_free.
  - split; [eapply evalArgs_error_is_bounds,Run|].
    pose proof (@call_argument_error_frame c _ l d args err budget Run Pre (compiler_analysis (framed_compiler State))) as Exit.
    eapply branch_weaken; [intros u Eq; exact Eq| |exact (full_exits_keeps Exit)].
    intros u [Frame Keep]; destruct (@call_arguments_state G c l d u F budget args L State Alloc Tier Bound Frame Keep) as [Next Post].
    split; [exact Next|apply spost_gpost,Post].
Qed.
Print Assumptions physical_call_preparation.
End AguaLPhysicalCallPreparation.
