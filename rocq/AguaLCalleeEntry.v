(** Incoming ABI values survive the real prologue, and stack-argument
    separation follows from callee/caller address geometry. This constructs
    the initialization precondition instead of assuming it afterward. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64RegFrame AguaL AguaLGenObserve AguaLCompileContext AguaLLocalState
  AguaLFunctionAllocation AguaLFunctionPrologue AguaLMachineLocals AguaLParameterEntry AguaLAllocatedParameters
  AguaLCopyParameterStep AguaLParameterSeparation AguaLParameterBelow.
Import ListNotations X64Words X64 X64RegFrame AguaLGenObserve AguaLCompileContext AguaLLocalState AguaLFunctionAllocation
  AguaLFunctionPrologue AguaLMachineLocals AguaLParameterEntry AguaLAllocatedParameters AguaLCopyParameterStep AguaLParameterSeparation AguaLParameterBelow.
Set Implicit Arguments.
Module AguaLCalleeEntry.
Record CalleeEntry c fd vs d : Prop := {
  ce_count : length vs=AguaL.nparams fd;
  ce_size : (AguaL.nparams fd<=AguaL.nlocals fd)%nat;
  ce_nlocals : localsCount c=AguaL.nlocals fd;
  ce_allocation : allocation c=functionAllocation fd;
  ce_tier : tierVariable c=tierOf fd;
  ce_results : resultCount c=statementResults (AguaL.body fd);
  ce_fit : (8*Z.of_nat (localsCount c)<=wordModulus)%Z;
  ce_values : if (AguaL.nparams fd<=?length argRegs)%nat then
    forall j r,nth_error (firstn (AguaL.nparams fd) argRegs) j=Some r -> regs d r=nth j vs (W 0)
    else forall j v,nth_error vs j=Some v -> load 8 (dmem d) (paramAddr d j)=Some (U v);
  ce_stack_arguments : (length argRegs<AguaL.nparams fd)%nat ->
    ((U (regs d RSP)<=U (regs d RSI))%Z \/
      (U (regs d RSI)+8*Z.of_nat (AguaL.nparams fd)<=U (regs d RSP)-8*Z.of_nat (functionFrame fd))%Z) /\
    (U (regs d RSI)+8*Z.of_nat (AguaL.nparams fd)<=wordModulus)%Z
}.
Lemma argument_prologue_free r : In r argRegs -> ~prologueRegisters r.
Proof. cbn [argRegs In]; unfold prologueRegisters,regUnion,oneReg; intuition congruence. Qed.
Lemma prologue_parameter_address d t A i : RegFrame A d t -> ~A RSI -> paramAddr t i=paramAddr d i.
Proof. intros Frame Free; rewrite !param_offset,(rf_regs Frame RSI Free); reflexivity. Qed.
Theorem callee_after_prologue c fd vs d t m : CalleeEntry c fd vs d ->
  RegValue prologueRegisters d t RSP (frameBase fd (regs d RSP)) ->
  LocalsAt c (machineSource m c t) t ->
  (AguaLFunctionTrees.AguaLFunctionTrees.frameless fd=false -> (8*Z.of_nat (functionFrame fd)<=U (regs d RSP))%Z) ->
  ParameterEntryPre c fd (machineSource m c t) t vs.
Proof.
  intros P V Locals Room; constructor.
  - exact (ce_count P).
  - exact (ce_nlocals P).
  - exact (ce_size P).
  - exact (ce_allocation P).
  - exact (ce_tier P).
  - exact Locals.
  - exact (ce_fit P).
  - pose proof (ce_values P) as Input; destruct (AguaL.nparams fd<=?length argRegs)%nat eqn:Register.
    + intros j r R; rewrite (rf_regs (rv_frame V) r); [apply Input; exact R|].
      apply argument_prologue_free; destruct (@firstn_lookup reg argRegs (AguaL.nparams fd) j r R) as [_ Original].
      eapply nth_error_In; exact Original.
    + intros j v E; rewrite (rf_memory (rv_frame V)),(@prologue_parameter_address d t prologueRegisters j (rv_frame V)
        ltac:(unfold prologueRegisters,regUnion,oneReg; intuition discriminate)); apply Input; exact E.
  - intros Many x X j J b B; destruct (ce_stack_arguments P Many) as [Above Fit].
    assert (NoFrame: AguaLFunctionTrees.AguaLFunctionTrees.frameless fd=false) by (apply stack_parameters_framed; [exact (ce_size P)|exact Many]).
    apply parameter_separated_frame with (entrySP:=regs d RSP) (words:=functionFrame fd) (count:=length vs).
    + rewrite (rv_value V); unfold frameBase; rewrite NoFrame; reflexivity.
    + apply Room,NoFrame.
    + rewrite (rf_regs (rv_frame V) RSI ltac:(unfold prologueRegisters,regUnion,oneReg; intuition discriminate)),(ce_count P); exact Above.
    + rewrite (rf_regs (rv_frame V) RSI ltac:(unfold prologueRegisters,regUnion,oneReg; intuition discriminate)),(ce_count P); exact Fit.
    + apply in_seq in X; unfold functionFrame; pose proof (ce_count P); pose proof (ce_size P); lia.
    + exact J.
    + exact B.
Qed.
Print Assumptions callee_after_prologue.
End AguaLCalleeEntry.
