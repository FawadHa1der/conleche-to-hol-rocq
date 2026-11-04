(** Actual ResultLayout ownership and separation derived from physical
    MemRel/frame geometry. No result-cell oracle is required by Return. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames X64MemoryOwnership AguaL AguaLTemps AguaLCompileExpr AguaLCompileContext
  AguaLTable AguaLResultsContract AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRegions AguaLPhysicalSeparation
  AguaLPhysicalFrame AguaLPhysicalFrameFit AguaLTemporaryFit AguaLPhysicalResultRegions.
Import X64Words X64 X64Memory X64Frames X64MemoryOwnership AguaLTemps AguaLCompileExpr AguaLCompileContext
  AguaLTable AguaLResultsContract AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRegions AguaLPhysicalSeparation
  AguaLPhysicalFrame AguaLPhysicalFrameFit AguaLTemporaryFit AguaLPhysicalResultRegions.
Set Implicit Arguments.
Module AguaLPhysicalResultLayout.
Theorem physical_result_layout G c l d F budget k limit : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F ->
  TmpFit (localsCount c) F 0 budget -> (k<=budget)%nat -> (limit<=nres (layoutTable G))%nat -> ResultLayout c d k limit.
Proof.
  intros L M T R Bounds Fit Inputs Count; constructor.
  - intros j J; rewrite (@physical_result_addr G c d j T R); apply load_owned; intros b B.
    rewrite address_offset; apply (mem_result M),result_cell; lia.
  - intros j q J Q Other b B; rewrite !(@physical_result_addr G c d _ T R).
    eapply result_region_disjoint; [exact L|lia|lia|exact Other|exact B].
  - intros j q J Q b B Region; rewrite (@physical_result_addr G c d j T R) in Region.
    pose proof (@result_region_addresses G j L ltac:(lia) _ Region) as Result.
    assert (Stack:InStack G (Z.to_nat (U (offset (addr d (tmp (exprContext c) q)) b)))).
    { eapply fit_temporary_stack; [exact L|exact Bounds|exact Fit|].
      exists q; split; [lia|exists b; split; [exact B|f_equal; apply tmpAddr_slot]]. }
    exact (@layout_table_stack G L _ (result_in_table Result) Stack).
Qed.
Print Assumptions physical_result_layout.
End AguaLPhysicalResultLayout.
