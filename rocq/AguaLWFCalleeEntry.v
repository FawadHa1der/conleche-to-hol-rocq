(** The exact checked function context discharges callee metadata, parameter
    and fixed-width frame bounds. Only actual incoming ABI contents and
    stack geometry remain physical call-site obligations. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLCompileContext AguaLFunctionAllocation AguaLCompileFunction
  AguaLCopyParameterStep AguaLCalleeEntry AguaLTable AguaLCompilerWF AguaLWFReads AguaLWFProgram.
Import ListNotations X64Words X64 AguaLCompileContext AguaLFunctionAllocation AguaLCompileFunction
  AguaLCopyParameterStep AguaLCalleeEntry AguaLTable AguaLCompilerWF AguaLWFReads AguaLWFProgram.
Set Implicit Arguments.
Module AguaLWFCalleeEntry.
Record IncomingABI fd vs d : Prop := {
  incoming_values : if (AguaL.nparams fd<=?List.length argRegs)%nat then
    forall j r,nth_error (firstn (AguaL.nparams fd) argRegs) j=Some r -> regs d r=nth j vs (W 0)
    else forall j v,nth_error vs j=Some v -> load 8 (dmem d) (paramAddr d j)=Some (U v);
  incoming_stack : (List.length argRegs<AguaL.nparams fd)%nat ->
    ((U (regs d RSP)<=U (regs d RSI))%Z \/
      (U (regs d RSI)+8*Z.of_nat (AguaL.nparams fd)<=U (regs d RSP)-8*Z.of_nat (functionFrame fd))%Z) /\
    (U (regs d RSI)+8*Z.of_nat (AguaL.nparams fd)<=wordModulus)%Z
}.
Theorem functionWF_callee_entry t p results stacks f fd d vs : functionWF p t fd=true ->
  List.length vs=AguaL.nparams fd -> IncomingABI fd vs d ->
  CalleeEntry (functionContext (projectTable t) (nres t) results stacks f fd) fd vs d.
Proof.
  intros WF Count ABI; constructor; try reflexivity.
  - exact Count.
  - exact (proj1 (@functionWF_parts p t fd WF)).
  - exact (proj2 (@functionWF_frame_fits p t fd WF)).
  - exact (incoming_values ABI).
  - exact (incoming_stack ABI).
Qed.
Theorem programWF_callee_entry t p results stacks f fd d vs : programWF t p=true -> AguaL.lookup p f=Some fd ->
  List.length vs=AguaL.nparams fd -> IncomingABI fd vs d ->
  CalleeEntry (functionContext (projectTable t) (nres t) results stacks f fd) fd vs d.
Proof. intros WF Found Count ABI; eapply functionWF_callee_entry; [eapply programWF_lookup; eauto|exact Count|exact ABI]. Qed.
Print Assumptions programWF_callee_entry.
End AguaLWFCalleeEntry.
