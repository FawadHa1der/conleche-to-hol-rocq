(** Physical success-result padding needs no language frame or temporary
    stack. Its result-area writes preserve source memory and caller saves. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership X64Hoare X64Frames X64FullFrame X64Ownership
  AguaL AguaLCompileContext AguaLCompileValues AguaLTable AguaLResultsContract AguaLTrampolineResults AguaLCompilerOutcome
  AguaLTableStateFrames AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalResultRegions
  AguaLPhysicalResultSafety AguaLPhysicalDefaultResults AguaLProtectedMemory AguaLStatementPost AguaLPhysicalMemoryPost.
Import ListNotations X64Words X64 X64Memory X64MemoryOwnership X64Hoare X64Frames X64FullFrame X64Ownership
  AguaLCompileContext AguaLCompileValues AguaLTable AguaLResultsContract AguaLTrampolineResults AguaLCompilerOutcome
  AguaLTableStateFrames AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalResultRegions
  AguaLPhysicalResultSafety AguaLPhysicalDefaultResults AguaLProtectedMemory AguaLStatementPost AguaLPhysicalMemoryPost.
Set Implicit Arguments.
Module AguaLTrampolineResultPhysical.
Theorem zero_result_layout G c m d limit : LayoutOk G -> MemRel G m (dmem d) -> tab c=projectTable (layoutTable G) ->
  U (regs d R15)=Z.of_nat (tableAddress G) -> (limit<=nres (layoutTable G))%nat -> ResultLayout c d 0 limit.
Proof.
  intros L Memory Table Pointer Count; constructor.
  - intros j J; rewrite (@physical_result_addr G c d j Table Pointer); apply load_owned; intros b B.
    rewrite address_offset; apply (mem_result Memory),result_cell; lia.
  - intros j q J Q Other b B; rewrite !(@physical_result_addr G c d _ Table Pointer).
    eapply result_region_disjoint; [exact L|lia|lia|exact Other|exact B].
  - intros j q J Q; lia.
Qed.
Theorem result_area_addresses G c d first count : LayoutOk G -> tab c=projectTable (layoutTable G) ->
  U (regs d R15)=Z.of_nat (tableAddress G) -> (first+count<=nres (layoutTable G))%nat ->
  ResultAddresses G (resultMemory c d first count).
Proof.
  intros L Table Pointer End q [j [J [Big Region]]]; rewrite (@physical_result_addr G c d j Table Pointer) in Region.
  exact (@result_region_addresses G j L ltac:(lia) q Region).
Qed.
Theorem result_area_post G c m d u first count : LayoutOk G -> MemRel G m (dmem d) -> tab c=projectTable (layoutTable G) ->
  U (regs d R15)=Z.of_nat (tableAddress G) -> (first+count<=nres (layoutTable G))%nat ->
  FullFrame (resultRegisters first count) (resultMemory c d first count) d u -> Keeps d u ->
  MemRel G m (dmem u) /\ GPost G 0 d u.
Proof.
  intros L Memory Table Pointer End Frame Keep.
  pose proof (@result_area_addresses G c d first count L Table Pointer End) as Regions.
  assert (Protected:Pres G 0 (dmem d) (dmem u)).
  { eapply pres_of_frame; [exact Keep|exact Frame|]. intros q Q; eapply result_addresses_writable; [exact Regions|exact Q]. }
  split.
  - eapply physical_table_post with (c:=c) (l:=AguaL.State m (AguaL.localsInit [])) (l':=AguaL.State m (AguaL.localsInit [])) (d:=d) (top:=0);
      [exact L|exact Memory|split; reflexivity| | |exact Protected|lia].
    + eapply table_state_fullFrame; [eapply physical_table_state; [exact L|exact Memory|exact Table|exact Pointer]| |exact Frame|].
      * eapply physical_result_table_safe; [exact L|exact Memory|exact Table|exact Pointer|exact Regions].
      * apply result_registers_control; cbn [In]; auto.
    + rewrite (full_regs Frame R15); [exact Pointer|apply result_registers_control; cbn [In]; auto].
  - constructor; [apply (full_regs Frame),result_registers_control; cbn [In]; auto|exact Protected].
Qed.
Theorem physical_pad_results G c m d vs first : LayoutOk G -> MemRel G m (dmem d) -> tab c=projectTable (layoutTable G) ->
  U (regs d R15)=Z.of_nat (tableAddress G) -> (List.length vs<=first<=nres (layoutTable G))%nat ->
  (forall i,(i<first)%nat -> ResultAt c d i (nth i vs (W 0))) ->
  Triple (loadRes c 0 first (nres (layoutTable G)-first)) (fun u=>u=d)
    (fun u=>MemRel G m (dmem u) /\ GPost G 0 d u /\ ProgramResults G vs u).
Proof.
  intros L Memory Table Pointer [Size Count] Values.
  pose proof (@zero_result_layout G c m d (nres (layoutTable G)) L Memory Table Pointer ltac:(lia)) as Layout.
  pose proof (@pad_results_correct c d vs first (nres (layoutTable G)) ltac:(lia) Layout Values) as Correct.
  eapply triple_weaken; [intros u Eq; exact Eq| |exact (@triple_keeps _ _ _ d eq_refl Correct)].
  intros u [[Frame Results] Keep]; destruct (@result_area_post G c m d u first (nres (layoutTable G)-first) L Memory Table Pointer ltac:(lia) Frame Keep) as [Mem Post].
  split; [exact Mem|split; [exact Post|split; [lia|]]].
  intros i I; specialize (Results i I); unfold ProgramResultAt,ResultAt in *; destruct (i<?maxRes)%nat; [exact Results|].
  rewrite (@physical_result_addr G c u i Table) in Results; [exact Results|].
  rewrite (full_regs Frame R15); [exact Pointer|apply result_registers_control; cbn [In]; auto].
Qed.
Print Assumptions physical_pad_results.
End AguaLTrampolineResultPhysical.
