(** Exact Return footprints preserve the caller, source heap, descriptors
    and ownership while writing only temporary slots and result cells. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64RegFrame X64FullFrame X64Ownership AguaL AguaLTemps AguaLActualTemps
  AguaLCompileContext AguaLTable AguaLCommandRegisters AguaLResultsContract AguaLReturnFallback AguaLDirectReturnContract AguaLActualReturn
  AguaLTableState AguaLTableStateFrames AguaLEvaluationState AguaLStackState AguaLFramedState AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalFrameFit AguaLTemporaryFit AguaLPhysicalResultRegions AguaLPhysicalResultSafety AguaLPhysicalMemoryPost AguaLProtectedMemory AguaLStatementPost.
Import ListNotations X64Words X64 X64Frames X64RegFrame X64FullFrame X64Ownership AguaLTemps AguaLActualTemps
  AguaLCompileContext AguaLTable AguaLCommandRegisters AguaLResultsContract AguaLReturnFallback AguaLDirectReturnContract AguaLActualReturn
  AguaLTableState AguaLTableStateFrames AguaLEvaluationState AguaLStackState AguaLFramedState AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalFrameFit AguaLTemporaryFit AguaLPhysicalResultRegions AguaLPhysicalResultSafety AguaLPhysicalMemoryPost AguaLProtectedMemory AguaLStatementPost.
Set Implicit Arguments.
Module AguaLPhysicalReturnPost.
Lemma result_not_control j r : In r [RSP;RBP;R14;R15] -> r<>resReg j.
Proof.
  do 5 (destruct j as [|j]; [cbn [resReg In]; intros R E; subst r; intuition discriminate|]);
    cbn [resReg In]; intros R E; subst r; intuition discriminate.
Qed.
Lemma return_control_free c r : In r [RSP;RBP;R14;R15] -> ~returnRegs c r.
Proof.
  intros Reserved [Pool|[Scratch|[CX|[j [_ [_ Eq]]]]]].
  - pose proof (@pool_no_reserved c r Pool) as [SP [BP [Fuel Table]]]; cbn [In] in Reserved; intuition congruence.
  - cbn [In] in Reserved; unfold scratch in Scratch; intuition congruence.
  - cbn [In] in Reserved; unfold oneReg in CX; intuition congruence.
  - exact (@result_not_control j r Reserved Eq).
Qed.
Theorem return_result_addresses G c d : LayoutOk G -> tab c=projectTable (layoutTable G) ->
  U (regs d R15)=Z.of_nat (tableAddress G) -> (resultCount c<=nres (layoutTable G))%nat ->
  ResultAddresses G (resultMemory c d 0 (resultCount c)).
Proof.
  intros L T R Count q [j [J [Big Reg]]]; rewrite (@physical_result_addr G c d j T R) in Reg.
  eapply result_region_addresses with (j:=j); [exact L|lia|exact Reg].
Qed.
Theorem physical_return_post G c l d u F budget es : LayoutOk G -> FramedState G c l d F budget ->
  (resultCount c<=nres (layoutTable G))%nat -> (tempsS (allocation c) (resultCount c) (AguaL.Return es)<=budget)%nat ->
  FullFrame (returnRegs c) (actualReturnMem c d es) d u -> Keeps d u ->
  MemRel G (AguaL.heap l) (dmem u) /\ SPost G F d u.
Proof.
  intros L State Count Bound Frame Keep.
  assert (Results:ResultAddresses G (resultMemory c d 0 (resultCount c))).
  { apply return_result_addresses; [exact L|exact (framed_projection State)|exact (framed_table State)|exact Count]. }
  assert (Fit:TmpFit (localsCount c) F 0 (tempsS (allocation c) (resultCount c) (AguaL.Return es))).
  { eapply tmp_fit_mono; [exact (framed_temps_fit State)|exact Bound]. }
  assert (Post:SPost G F d u).
  { constructor.
    - apply (full_regs Frame),return_control_free; cbn [In]; auto.
    - apply (full_regs Frame),return_control_free; cbn [In]; auto.
    - apply (full_regs Frame),return_control_free; cbn [In]; auto.
    - rewrite (full_regs Frame R14); [lia|apply return_control_free; cbn [In]; auto].
    - eapply pres_of_frame; [exact Keep|exact Frame|]; intros q [Temp|Result].
      + eapply fit_temporary_writable; [exact L|exact (framed_bounds State)|exact Fit|exact Temp].
      + eapply result_addresses_writable; [exact Results|exact Result]. }
  split; [|exact Post]; eapply physical_statement_post; [exact L|exact (framed_memory State)|exact (framed_bounds State)|split; reflexivity| |
    exact (framed_table State)|exact Post].
  eapply table_state_fullFrame; [exact (evaluation_table (framed_evaluation State))| |exact Frame|apply return_control_free; cbn [In]; auto].
  apply table_safe_union.
  - eapply table_safe_mono; [|exact (evaluation_separate (framed_evaluation State))].
    unfold directMemory; apply temp_mono; lia.
  - apply physical_result_table_safe; [exact L|exact (framed_memory State)|exact (framed_projection State)|exact (framed_table State)|exact Results].
Qed.
Print Assumptions physical_return_post.
End AguaLPhysicalReturnPost.
