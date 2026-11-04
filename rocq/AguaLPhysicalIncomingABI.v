(** Prepared caller arguments become the callee's actual IncomingABI after
    the CALL push, for both register and stack argument modes. Every stack
    argument byte is proved disjoint from the pushed return-address word. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare AguaL AguaLTemps AguaLCompileExpr AguaLCompileContext
  AguaLArgsContract AguaLCallArguments AguaLCopyParameterStep AguaLParameterSeparation AguaLAllocatedParameters AguaLWFCalleeEntry
  AguaLPhysicalLayout AguaLPhysicalFrame AguaLTemporaryFit AguaLPhysicalCallPush AguaLPhysicalArgumentGeometry.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64CallHoare AguaLTemps AguaLCompileExpr AguaLCompileContext
  AguaLArgsContract AguaLCallArguments AguaLCopyParameterStep AguaLParameterSeparation AguaLAllocatedParameters AguaLWFCalleeEntry
  AguaLPhysicalLayout AguaLPhysicalFrame AguaLTemporaryFit AguaLPhysicalCallPush AguaLPhysicalArgumentGeometry.
Set Implicit Arguments.
Module AguaLPhysicalIncomingABI.
Lemma call_parameter_address c d next j : regs d RSI=addr d (tmp (exprContext c) 0) ->
  paramAddr (callState d next) j=addr d (tmp (exprContext c) j).
Proof.
  intro Pointer; rewrite param_offset,call_register by discriminate; rewrite Pointer.
  replace (addr d (tmp (exprContext c) 0)) with (tmpAddr (regs d RSP) (localsCount c) 0) by (symmetry; apply tmpAddr_slot).
  replace (addr d (tmp (exprContext c) j)) with (tmpAddr (regs d RSP) (localsCount c) j) by (symmetry; apply tmpAddr_slot).
  unfold tmpAddr; rewrite offset_add; f_equal; lia.
Qed.
Theorem physical_incoming_abi G c fd args vs d F budget next : LayoutOk G -> FrameBounds G d F ->
  TmpFit (localsCount c) F 0 budget -> CallRoom G d -> List.length args=List.length vs ->
  List.length vs=AguaL.nparams fd -> (registerArguments args=false -> (List.length vs<=budget)%nat) ->
  CallValues c args d vs -> IncomingABI fd vs (callState d next).
Proof.
  intros L Bounds Fit Room ArgsCount Count Space Values.
  unfold CallValues,registerArguments in Values; rewrite ArgsCount,Count in Values.
  destruct (AguaL.nparams fd<=?List.length argRegs)%nat eqn:Small.
  - constructor.
    + rewrite Small; intros j r Arg.
      destruct (@firstn_lookup reg argRegs (AguaL.nparams fd) j r Arg) as [J At].
      assert (Value:nth_error vs j=Some (nth j vs (W 0))) by (apply nth_error_nth'; lia).
      destruct (Values j _ Value) as [r' [At' V]]; rewrite At in At'; inversion At'; subst r'.
      rewrite call_register; [exact V|].
      pose proof (nth_error_In _ _ At); cbn [argRegs In] in H; intuition congruence.
    + apply Nat.leb_le in Small; intros Many; lia.
  - destruct Values as [Saved Pointer].
    assert (Slots:(List.length vs<=budget)%nat).
    { apply Space; unfold registerArguments; rewrite ArgsCount,Count; exact Small. }
    assert (Positive:(0<List.length vs)%nat).
    { apply Nat.leb_gt in Small; cbn [argRegs List.length] in Small; lia. }
    constructor.
    + rewrite Small; intros j v Value; rewrite (@call_parameter_address c d next j Pointer).
      replace (load 8 (dmem (callState d next)) (addr d (tmp (exprContext c) j))) with
        (load 8 (dmem d) (addr d (tmp (exprContext c) j))).
      * exact (Saved j v Value).
      * symmetry; apply load_ext; intros b Byte; apply call_preserves_above with (G:=G); [exact Room|].
        eapply temporary_byte_above; [exact L|exact Bounds|exact Fit| |exact Byte].
        assert (J:(j<List.length vs)%nat) by (apply nth_error_Some; rewrite Value; discriminate); lia.
    + intros Many; pose proof (@argument_block_bounds G c d F budget (List.length vs) L Bounds Fit ltac:(lia)) as [Above End].
      rewrite (@call_register d next RSI ltac:(discriminate)),Pointer; split.
      * left; rewrite call_stack,(@call_sp_unsigned G d Room); lia.
      * rewrite <-Count; lia.
Qed.
Print Assumptions physical_incoming_abi.
End AguaLPhysicalIncomingABI.
