(** Concrete post-call result copying preserves physical heap representation
    and protected memory, and writes exactly source setLocs. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame X64Ownership
  AguaL AguaLCompileContext AguaLLocalTarget AguaLLocalState AguaLTable AguaLCopyResultsContract AguaLCallResults AguaLPhysicalCallResultsPre
  AguaLPhysicalReturn AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLTemporaryFit AguaLPhysicalFrameFit
  AguaLPhysicalPoolPost AguaLPhysicalInitializationPost AguaLProtectedMemory AguaLStatementPost.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame X64Ownership
  AguaLCompileContext AguaLLocalTarget AguaLLocalState AguaLTable AguaLCopyResultsContract AguaLCallResults AguaLPhysicalCallResultsPre
  AguaLPhysicalReturn AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLTemporaryFit AguaLPhysicalFrameFit
  AguaLPhysicalPoolPost AguaLPhysicalInitializationPost AguaLProtectedMemory AguaLStatementPost.
Set Implicit Arguments.
Module AguaLPhysicalCallResults.
Theorem physical_copy_results_post G c l d u F xs vs : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  FrameBounds G d F -> SlotFit c F -> allocation c=[] -> (forall x,In x xs -> (x<localsCount c)%nat) ->
  CopyResultsResult c l d xs vs u -> Keeps d u -> MemRel G (AguaL.heap l) (dmem u) /\ SPost G F d u.
Proof.
  intros L Memory Bounds Slots Alloc Names Copied Keep; pose proof (copied_frame Copied) as Frame; split.
  - eapply physical_memory_full_frame; [exact L|exact Memory| |exact Frame|exact Keep].
    intros q [x [X Region]]; eapply fit_local_stack with (x:=x); [exact L|exact Bounds|exact Slots|apply Names,X|].
    unfold localRegion; rewrite Alloc; exact Region.
  - constructor.
    + apply (full_regs Frame); unfold oneReg; discriminate.
    + apply (full_regs Frame); unfold oneReg; discriminate.
    + apply (full_regs Frame); unfold oneReg; discriminate.
    + rewrite (full_regs Frame R14); [lia|unfold oneReg; discriminate].
    + eapply pres_of_frame; [exact Keep|exact Frame|].
      intros q [x [X Region]]; eapply fit_local_writable with (x:=x); [exact L|exact Bounds|exact Slots|apply Names,X|].
      unfold localRegion; rewrite Alloc; exact Region.
Qed.
Theorem physical_call_results G c callee l d F xs vs : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> tab callee=tab c -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  FrameBounds G d F -> SlotFit c F -> LocalsFit c -> allocation c=[] -> LocalsAt c l d ->
  (forall x,In x xs -> (x<localsCount c)%nat) -> (resultCount callee<=nres (layoutTable G))%nat -> ResultOut callee vs d ->
  Triple (transferResults c xs (resultCount callee)) (fun u=>u=d)
    (fun u=>MemRel G (AguaL.heap l) (dmem u) /\ LocalsAt c (AguaL.setLocs l xs vs) u /\ SPost G F d u).
Proof.
  intros L Memory Table CT R Bounds Slots Fit Alloc Locals Names Count Results.
  pose proof (@physical_call_results_pre G c callee l d F xs vs L Table CT R Bounds Slots Fit Alloc Locals Names Count Results) as Pre.
  pose proof (@transferResults_correct c l d xs vs (resultCount callee) Pre) as Copy.
  eapply triple_weaken; [intros u Eq; exact Eq| |exact (@triple_keeps _ _ _ d eq_refl Copy)].
  intros u [Copied Keep].
  destruct (@physical_copy_results_post G c l d u F xs vs L Memory Bounds Slots Alloc Names Copied Keep) as [M Post].
  split; [exact M|split; [exact (copied_locals Copied)|exact Post]].
Qed.
Print Assumptions physical_call_results.
End AguaLPhysicalCallResults.
