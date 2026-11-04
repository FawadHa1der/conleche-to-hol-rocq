(** The actual table argument block survives the first CALL. With enough
    checked frame space, its layout-derived disjoint placement supplies
    the complete incoming ABI, including tables below the language stack. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64FullFrame X64CallHoare AguaL
  AguaLCompileContext AguaLAllocatedParameters AguaLFunctionAllocation AguaLCopyParameterStep AguaLParameterSeparation AguaLWFCalleeEntry
  AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalCallPush AguaLEntryCallPush AguaLEntryArgumentLayout.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Frames X64FullFrame X64CallHoare
  AguaLCompileContext AguaLAllocatedParameters AguaLFunctionAllocation AguaLCopyParameterStep AguaLParameterSeparation AguaLWFCalleeEntry
  AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalCallPush AguaLEntryCallPush AguaLEntryArgumentLayout.
Set Implicit Arguments.
Module AguaLEntryIncomingABI.
Definition EntryArgsReady G fd vs d := if (AguaL.nparams fd<=?List.length argRegs)%nat then
  forall j r,nth_error (firstn (AguaL.nparams fd) argRegs) j=Some r -> regs d r=nth j vs (W 0)
  else regs d RSI=address (argumentStart G) /\
    forall j v,nth_error vs j=Some v -> load 8 (dmem d) (address (argumentAddress G j))=Some (U v).
Lemma entry_argument_cell G j b : (j<entryArguments G)%nat -> (b<8)%nat ->
  InTable G (argumentAddress G j+b).
Proof. intros J B; apply argument_in_table; unfold argumentAddress; rewrite <-argument_end; lia. Qed.
Theorem call_preserves_entry_argument G d next j : LayoutOk G -> U (regs d RSP)=Z.of_nat (stackHigh G) ->
  (stackLow G+8<=stackHigh G)%nat -> (j<entryArguments G)%nat ->
  load 8 (dmem (callState d next)) (address (argumentAddress G j))=load 8 (dmem d) (address (argumentAddress G j)).
Proof.
  intros L SP Room J; apply load_ext; intros b B; apply (full_memory (call_effects d next)).
  intro Changed; pose proof (@entry_call_region G d _ SP Room Changed) as Stack.
  rewrite address_offset,address_value in Stack.
  - rewrite Nat2Z.id in Stack; exact (layout_table_stack L (@entry_argument_cell G j b J B) Stack).
  - pose proof (layout_table_end L); pose proof (@entry_argument_cell G j b J B); unfold InTable in H0; lia.
Qed.
Theorem entry_incoming_abi G fd vs d next : LayoutOk G -> List.length vs=AguaL.nparams fd ->
  AguaL.nparams fd=entryArguments G -> EntryArgsReady G fd vs d ->
  U (regs d RSP)=Z.of_nat (stackHigh G) -> (stackLow G+8<=stackHigh G)%nat ->
  ((List.length argRegs<AguaL.nparams fd)%nat ->
    (Z.of_nat (stackLow G)+8+8*Z.of_nat (functionFrame fd)<=Z.of_nat (stackHigh G))%Z) ->
  IncomingABI fd vs (callState d next).
Proof.
  intros L Count Arity Ready SP Room Frame; unfold EntryArgsReady in Ready.
  destruct (AguaL.nparams fd<=?List.length argRegs)%nat eqn:Small.
  - constructor.
    + rewrite Small; intros j r At; rewrite call_register; [apply Ready,At|].
      destruct (@firstn_lookup reg argRegs (AguaL.nparams fd) j r At) as [_ Original].
      pose proof (nth_error_In _ _ Original) as H.
      cbn [argRegs In] in H; intuition congruence.
    + apply Nat.leb_le in Small; intro Many; lia.
  - destruct Ready as [Pointer Values]; constructor.
    + rewrite Small; intros j v At; rewrite param_offset,call_register by discriminate; rewrite Pointer,address_offset.
      change (load 8 (dmem (callState d next)) (address (argumentAddress G j))=Some (U v)).
      rewrite (@call_preserves_entry_argument G d next j L SP Room); [apply Values,At|].
      assert (j<List.length vs)%nat by (apply nth_error_Some; rewrite At; discriminate); lia.
    + intro Many; eapply entry_argument_geometry; [exact L|exact Arity|cbn [argRegs List.length] in Many; lia| | |apply Frame,Many].
      * rewrite call_register by discriminate; exact Pointer.
      * rewrite call_stack,(@call_sp_unsigned G d (@entry_call_room G d SP Room)),SP; reflexivity.
Qed.
Print Assumptions entry_incoming_abi.
End AguaLEntryIncomingABI.
