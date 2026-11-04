(** Function fallthrough loads zeros directly into the result ABI. This
    exact loadRes path needs no temporary stack slots, even above maxRes. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame X64Ownership
  AguaL AguaLCompileContext AguaLCompileValues AguaLTable AguaLResultsContract AguaLLoadResults
  AguaLEvaluationState AguaLTableStateFrames AguaLFramedState AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalResultLayout AguaLPhysicalResultSafety AguaLPhysicalResultRegions AguaLPhysicalReturnPost
  AguaLPhysicalMemoryPost AguaLProtectedMemory AguaLStatementPost AguaLPhysicalReturn.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame X64Ownership
  AguaLCompileContext AguaLCompileValues AguaLTable AguaLResultsContract AguaLLoadResults
  AguaLEvaluationState AguaLTableStateFrames AguaLFramedState AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalResultLayout AguaLPhysicalResultSafety AguaLPhysicalResultRegions AguaLPhysicalReturnPost
  AguaLPhysicalMemoryPost AguaLProtectedMemory AguaLStatementPost AguaLPhysicalReturn.
Set Implicit Arguments.
Module AguaLPhysicalDefaultResults.
Lemma result_registers_control i n r : In r [RSP;RBP;R14;R15] -> ~resultRegisters i n r.
Proof.
  intros Reserved [CX|[j [_ [_ Eq]]]].
  - cbn [In] in Reserved; unfold oneReg in CX; intuition congruence.
  - exact (@result_not_control j r Reserved Eq).
Qed.
Theorem physical_results_post G c l d u F budget : LayoutOk G -> FramedState G c l d F budget ->
  (resultCount c<=nres (layoutTable G))%nat ->
  FullFrame (resultRegisters 0 (resultCount c)) (resultMemory c d 0 (resultCount c)) d u -> Keeps d u ->
  MemRel G (AguaL.heap l) (dmem u) /\ SPost G F d u.
Proof.
  intros L State Count Frame Keep.
  assert (Results:ResultAddresses G (resultMemory c d 0 (resultCount c))).
  { apply return_result_addresses; [exact L|exact (framed_projection State)|exact (framed_table State)|exact Count]. }
  assert (Post:SPost G F d u).
  { constructor.
    - apply (full_regs Frame),result_registers_control; cbn [In]; auto.
    - apply (full_regs Frame),result_registers_control; cbn [In]; auto.
    - apply (full_regs Frame),result_registers_control; cbn [In]; auto.
    - rewrite (full_regs Frame R14); [lia|apply result_registers_control; cbn [In]; auto].
    - eapply pres_of_frame; [exact Keep|exact Frame|].
      intros q Q; eapply result_addresses_writable; [exact Results|exact Q]. }
  split; [|exact Post]; eapply physical_statement_post; [exact L|exact (framed_memory State)|exact (framed_bounds State)|split; reflexivity| |
    exact (framed_table State)|exact Post].
  eapply table_state_fullFrame; [exact (evaluation_table (framed_evaluation State))| |exact Frame|
    apply result_registers_control; cbn [In]; auto].
  apply physical_result_table_safe; [exact L|exact (framed_memory State)|exact (framed_projection State)|exact (framed_table State)|exact Results].
Qed.
Theorem physical_default_results G c l d F budget : LayoutOk G -> FramedState G c l d F budget ->
  (resultCount c<=nres (layoutTable G))%nat ->
  Triple (loadRes c 0 0 (resultCount c)) (fun u=>u=d)
    (fun u=>MemRel G (AguaL.heap l) (dmem u) /\ SPost G F d u /\ ResultOut c [] u).
Proof.
  intros L State Count.
  assert (Pre:LoadResultsPre c d [] (resultCount c)).
  { split.
    - intros j v H; destruct j; discriminate.
    - eapply physical_result_layout; [exact L|exact (framed_memory State)|exact (framed_projection State)|exact (framed_table State)|
        exact (framed_bounds State)|exact (framed_temps_fit State)|cbn; lia|exact Count]. }
  pose proof (@loadRes_correct (resultCount c) c d [] (resultCount c) 0 ltac:(lia) Pre) as Correct.
  eapply triple_weaken; [intros u Eq; exact Eq| |exact (@triple_keeps _ _ _ d eq_refl Correct)].
  intros u [Loaded Keep]; destruct (@physical_results_post G c l d u F budget L State Count (results_frame Loaded) Keep) as [Memory Post].
  split; [exact Memory|split; [exact Post|split; [cbn; lia|]]].
  intros j J; apply (results_values Loaded); lia.
Qed.
Print Assumptions physical_default_results.
End AguaLPhysicalDefaultResults.
