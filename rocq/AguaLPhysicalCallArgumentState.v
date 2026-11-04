(** Caller argument preparation preserves the full shared physical state
    when the actual calling-context allocation and tier are empty. Its
    selected temporary footprint fits the real caller frame. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64FullFrame X64Ownership AguaL AguaLTemps AguaLCompileCond AguaLCompileContext
  AguaLCommandRegisters AguaLCallArguments AguaLTightCallArguments AguaLCompilerState AguaLPoolStateFrame AguaLFramedState
  AguaLPhysicalLayout AguaLPhysicalPoolFit AguaLStatementPost.
Import ListNotations X64Words X64 X64Frames X64FullFrame X64Ownership AguaLTemps AguaLCompileCond AguaLCompileContext
  AguaLCommandRegisters AguaLCallArguments AguaLTightCallArguments AguaLCompilerState AguaLPoolStateFrame AguaLFramedState
  AguaLPhysicalLayout AguaLPhysicalPoolFit AguaLStatementPost.
Set Implicit Arguments.
Module AguaLPhysicalCallArgumentState.
Lemma call_argument_pool c r : allocation c=[] -> tierVariable c=None -> callArgsRegs c r -> In r (pool c).
Proof.
  intros Alloc Tier [Arg|[Pool|Scratch]]; [|exact Pool|].
  - unfold pool; rewrite Alloc,Tier; change (In r [RAX;RCX;RDX;R11;R10;R9;R8;RDI;RSI]).
    cbn [argRegs In] in *; intuition.
  - unfold pool,registerPool; apply in_or_app; left; unfold scratch in Scratch; cbn [In]; intuition.
Qed.
Theorem call_arguments_state G c l d u F budget args : LayoutOk G -> FramedState G c l d F budget ->
  allocation c=[] -> tierVariable c=None -> (callArgumentTemps args<=budget)%nat ->
  FullFrame (callArgsRegs c) (tightCallMemory c d args) d u -> Keeps d u ->
  FramedState G c l u F budget /\ SPost G F d u.
Proof.
  intros L State Alloc Tier Bound Frame Keep.
  assert (Pool:FullFrame (fun r=>In r (pool c)) (tempRegion (regs d RSP) (localsCount c) 0 budget) d u).
  { eapply full_weaken; [intros r R; eapply call_argument_pool; [exact Alloc|exact Tier|exact R]| |exact Frame].
    unfold tightCallMemory; apply temp_mono; lia. }
  destruct (@fit_pool_post G c (AguaL.heap l) d u F 0 budget L (framed_memory State) (framed_bounds State)
    (framed_temps_fit State) Pool Keep) as [Memory Post].
  split; [|exact Post].
  eapply framed_after with (c:=c) (l:=l) (d:=d); [repeat split; reflexivity|exact State| |exact Memory|exact Post].
  constructor.
  - eapply stack_pool_frame; [exact (compiler_stack (framed_compiler State))|exact Pool|exact Keep].
  - eapply relative_fullFrame; [exact (compiler_relative (framed_compiler State))|exact Pool|].
    intro R; exact (proj2 (proj2 (proj2 (@pool_no_reserved c R15 R))) eq_refl).
  - exact (compiler_flow (framed_compiler State)).
Qed.
Print Assumptions call_arguments_state.
End AguaLPhysicalCallArgumentState.
