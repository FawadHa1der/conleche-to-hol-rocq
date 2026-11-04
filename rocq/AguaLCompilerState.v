(** Shared machine state and actual forward-analysis state at compiler
    control-flow boundaries. All fields are concrete representation,
    physical separation, allocation or source arithmetic facts. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64 X64FullFrame AguaL AguaLWordHeapStore AguaLGenObserve AguaLCompileContext AguaLTableState AguaLWFPool
  AguaLStackState AguaLStateContext AguaLFlowState AguaLBce AguaLBcePost AguaLGenErrorContract.
Import ListNotations X64 X64FullFrame AguaLWordHeapStore AguaLGenObserve AguaLCompileContext AguaLTableState AguaLWFPool
  AguaLStackState AguaLStateContext AguaLFlowState AguaLBce AguaLBcePost AguaLGenErrorContract.
Set Implicit Arguments.
Module AguaLCompilerState.
Record CompilerState c t w l d budget : Prop := {
  compiler_stack : StackState c t w l d budget;
  compiler_relative : RelativeTable t w d;
  compiler_flow : FlowState c l
}.
Lemma relative_fullFrame t w d u A B : RelativeTable t w d -> FullFrame A B d u -> ~A R15 -> RelativeTable t w u.
Proof.
  intros Rel F Free; unfold RelativeTable in *; destruct (AguaLTable.AguaLTable.tbl t) as [[a off]|]; [|exact I].
  rewrite (descriptor_full_frame _ F Free); exact Rel.
Qed.
Theorem compiler_post_state c t w l l' d u budget p fuel s A B : CompilerState c t w l d budget ->
  StackState c t w l' u budget -> FullFrame A B d u -> ~A R15 ->
  AguaL.step p (AguaL.exec p fuel) s l=AguaL.Ok (AguaL.Normal,l') ->
  CompilerState (withFacts c (postF (boundsFacts c) s)) t w l' u budget.
Proof.
  intros State Stack Frame Free Run; constructor.
  - apply state_withFacts,Stack.
  - eapply relative_fullFrame; [exact (compiler_relative State)|exact Frame|exact Free].
  - eapply flow_post; [exact (compiler_flow State)|exact Run].
Qed.
Theorem compiler_branch_state c t w l d u budget condition value A B : CompilerState c t w l d budget ->
  StackState c t w l u budget -> FullFrame A B d u -> ~A R15 -> AguaL.evalC condition l=AguaL.Ok value ->
  CompilerState (withFacts c (option_map (fun f=>condAll f condition value) (boundsFacts c))) t w l u budget.
Proof.
  intros State Stack Frame Free Eval; constructor.
  - apply state_withFacts,Stack.
  - eapply relative_fullFrame; [exact (compiler_relative State)|exact Frame|exact Free].
  - eapply flow_branch; [exact (compiler_flow State)|exact Eval].
Qed.
Theorem compiler_head_state c t w l d budget body : CompilerState c t w l d budget ->
  CompilerState (withFacts c (headF (boundsFacts c) body)) t w l d budget.
Proof.
  intro State; constructor; [apply state_withFacts; exact (compiler_stack State)|exact (compiler_relative State)|apply flow_head; exact (compiler_flow State)].
Qed.
Theorem compiler_analysis c t w l d budget : CompilerState c t w l d budget -> Analysis (genContext c) l.
Proof. intro State; apply flow_analysis; exact (compiler_flow State). Qed.
Print Assumptions compiler_post_state.
Print Assumptions compiler_branch_state.
End AguaLCompilerState.
