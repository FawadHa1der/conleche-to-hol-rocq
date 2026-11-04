(** Restore the complete compiler state after a source call, using the
    actual postF transfer. Calling functions have empty local allocation
    and no tier cache; all local values are in their protected frame. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLBce AguaLBcePost AguaLCompileContext AguaLLocalState AguaLTier AguaLAllocationFacts
  AguaLCopyResultsContract AguaLTable AguaLFlowState AguaLCompilerState AguaLStateContext AguaLFramedState
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalStackFit AguaLPhysicalRelative AguaLPhysicalGlobalState AguaLStatementPost.
Import ListNotations X64Words X64 AguaLBce AguaLBcePost AguaLCompileContext AguaLLocalState AguaLTier AguaLAllocationFacts
  AguaLCopyResultsContract AguaLTable AguaLFlowState AguaLCompilerState AguaLStateContext AguaLFramedState
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalStackFit AguaLPhysicalRelative AguaLPhysicalGlobalState AguaLStatementPost.
Set Implicit Arguments.
Module AguaLPhysicalCallState.
Theorem physical_call_state G c p fuel xs f args l l' d u F budget : LayoutOk G -> FramedState G c l d F budget ->
  allocation c=[] -> tierVariable c=None ->
  AguaL.step p (AguaL.exec p fuel) (AguaL.Call xs f args) l=AguaL.Ok (AguaL.Normal,l') ->
  MemRel G (AguaL.heap l') (dmem u) -> LocalsAt c l' u -> SPost G F d u ->
  FramedState G (withFacts c (postF (boundsFacts c) (AguaL.Call xs f args))) l' u F budget.
Proof.
  intros L State Alloc Tier Run Memory Locals Post.
  eapply framed_after with (c:=c) (l:=l) (d:=d); [repeat split; reflexivity|exact State| |exact Memory|exact Post].
  constructor.
  - apply state_withFacts; eapply fit_stack_state; [exact L|exact Memory|exact (framed_projection State)|
      rewrite (sp_table Post); exact (framed_table State)|eapply spost_frame_bounds; [exact (framed_bounds State)|exact Post]|
      exact (framed_locals_fit State)|exact (framed_temps_fit State)|exact (framed_slots_fit State)|exact Locals|
      apply empty_allocation_good,Alloc|].
    intros x X; change (tierVariable c=Some x) in X; rewrite Tier in X; discriminate.
  - apply physical_relative_table; [exact L|rewrite (sp_table Post); exact (framed_table State)].
  - eapply flow_post; [exact (compiler_flow (framed_compiler State))|exact Run].
Qed.
Print Assumptions physical_call_state.
End AguaLPhysicalCallState.
