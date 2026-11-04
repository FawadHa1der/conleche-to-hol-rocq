(** Complete actual compiler refinement by source fuel. The mutual
    induction constructs every function/callee and statement simulation;
    no callee contract remains as an assumed premise in these theorems. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Layout AguaL AguaLAllocationUses AguaLCompileContext AguaLCompileFunction AguaLFunctionTrees
  AguaLCompilerWF AguaLProgramFunctionFacts AguaLTable AguaLStatementAt AguaLAllStatements
  AguaLFunctionSimulation AguaLCallingExecSimulation AguaLCallingStepCompiler AguaLCallingFunctionComplete AguaLNoCallFunctionComplete.
Import X64Words X64 X64Layout AguaLAllocationUses AguaLCompileContext AguaLCompileFunction AguaLFunctionTrees
  AguaLCompilerWF AguaLProgramFunctionFacts AguaLTable AguaLStatementAt AguaLAllStatements
  AguaLFunctionSimulation AguaLCallingExecSimulation AguaLCallingStepCompiler AguaLCallingFunctionComplete AguaLNoCallFunctionComplete.
Set Implicit Arguments.
Module AguaLCompilerMutual.
Theorem compiler_mutual prog (h:Host prog) G p entryName start : AguaLPhysicalLayout.AguaLPhysicalLayout.LayoutOk G ->
  programWF (AguaLPhysicalLayout.AguaLPhysicalLayout.layoutTable G) p=true ->
  Segment prog start (compileFunctions (projectTable (AguaLPhysicalLayout.AguaLPhysicalLayout.layoutTable G))
    (nres (AguaLPhysicalLayout.AguaLPhysicalLayout.layoutTable G)) (resultsTable p) (stackTable entryName p) p) ->
  forall fuel,FunctionSimAt h G p entryName fuel /\ CallingExecSimAt h G p entryName fuel.
Proof.
  intros Layout Program Functions; induction fuel as [|fuel [FunctionIH ExecIH]].
  - split.
    + unfold FunctionSimAt; intros f fd Lookup m d vs target Memory Domain Minimum R Bounds Count ABI Space Counter.
      pose proof (U_range (regs d R14)); cbn [Z.of_nat] in Counter; lia.
    + unfold CallingExecSimAt; intros s c path l d F budget Domain Environment Before WF Bound Arity Need Counter.
      pose proof (U_range (regs d R14)); cbn [Z.of_nat] in Counter; lia.
  - assert (ExecNext:CallingExecSimAt h G p entryName (Datatypes.S fuel)).
    { unfold CallingExecSimAt; intros s c path l d F budget Domain Environment Before WF Bound Arity Need Counter.
      change (StatementRefinesAt h G c path p fuel l d F budget s).
      eapply (@calling_step_refines prog h G p entryName start Layout Program Functions fuel FunctionIH ExecIH s (all_statements s));
        [exact Domain|exact Environment|exact Before|exact WF|exact Bound|exact Arity|exact Need|].
      rewrite Nat2Z.inj_succ in Counter; lia. }
    split; [|exact ExecNext].
    unfold FunctionSimAt; intros f fd Lookup m d vs target Memory Domain Minimum R Bounds Count ABI Space Counter Return k K Code Conts.
    destruct (stmtCalls (AguaL.body fd)) eqn:Calling.
    + eapply (@calling_function_complete prog h G p entryName f fd (Datatypes.S fuel) m d vs target ExecNext Calling Program Lookup Layout
        Memory Domain Minimum R Bounds Count ABI Counter Return); [exact Code|exact Conts].
    + eapply (@no_call_function_complete G (resultsTable p) (stackTable entryName p) f fd p (Datatypes.S fuel) m d vs target Calling).
      * eapply program_function_wf; [exact Program|exact Lookup].
      * exact Layout.
      * exact Memory.
      * exact Domain.
      * exact Minimum.
      * exact R.
      * exact Bounds.
      * exact Count.
      * exact ABI.
      * exact Space.
      * exact Counter.
      * exact Return.
      * exact Code.
      * exact Conts.
Qed.
Theorem compiler_functions prog (h:Host prog) G p entryName start fuel : AguaLPhysicalLayout.AguaLPhysicalLayout.LayoutOk G ->
  programWF (AguaLPhysicalLayout.AguaLPhysicalLayout.layoutTable G) p=true ->
  Segment prog start (compileFunctions (projectTable (AguaLPhysicalLayout.AguaLPhysicalLayout.layoutTable G))
    (nres (AguaLPhysicalLayout.AguaLPhysicalLayout.layoutTable G)) (resultsTable p) (stackTable entryName p) p) ->
  FunctionSimAt h G p entryName fuel.
Proof. intros L WF Code; exact (proj1 (@compiler_mutual prog h G p entryName start L WF Code fuel)). Qed.
Print Assumptions compiler_mutual.
Print Assumptions compiler_functions.
End AguaLCompilerMutual.
