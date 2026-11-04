(** Complete ordinary Call under the function source-fuel induction
    hypothesis, including argument failure and real fuel exhaustion. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare X64CallHoare
  AguaL AguaLAllocationUses AguaLCompileContext AguaLCompileStmt AguaLCompileFunction AguaLCompilerWF AguaLActualTemps
  AguaLTable AguaLInitialFlow AguaLDeclaredHeap AguaLCallArguments AguaLCallFuel AguaLTightCallArguments AguaLWFCallFacts AguaLCallSource AguaLCallCode
  AguaLFramedState AguaLPhysicalLayout AguaLStatementPost AguaLStatementContract AguaLPhysicalCallPush AguaLNoCallFunctionComplete
  AguaLPhysicalCallPrefix AguaLPhysicalFunctionCallStatement AguaLFunctionSimulation AguaLFunctionTrees.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare X64CallHoare
  AguaLAllocationUses AguaLCompileContext AguaLCompileStmt AguaLCompileFunction AguaLCompilerWF AguaLActualTemps
  AguaLTable AguaLInitialFlow AguaLDeclaredHeap AguaLCallArguments AguaLCallFuel AguaLTightCallArguments AguaLWFCallFacts AguaLCallSource AguaLCallCode
  AguaLFramedState AguaLPhysicalLayout AguaLStatementPost AguaLStatementContract AguaLPhysicalCallPush AguaLNoCallFunctionComplete
  AguaLPhysicalCallPrefix AguaLPhysicalFunctionCallStatement AguaLFunctionSimulation AguaLFunctionTrees.
Set Implicit Arguments.
Module AguaLPhysicalFunctionCallComplete.
Local Opaque callState.
Theorem physical_function_call_complete prog (h:Host prog) G c path entryName xs f args fd p fuel l d F budget :
  let stacks:=stackTable entryName p in
  let callee:=functionContext (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks f fd in
  FunctionSimAt h G p entryName fuel -> programWF (layoutTable G) p=true -> LayoutOk G -> FramedState G c l d F budget -> allocation c=[] -> tierVariable c=None ->
  stmtWF p (localsCount c) (layoutTable G) (AguaL.Call xs f args)=true -> AguaL.lookup p f=Some fd ->
  DeclaredHeap (layoutTable G) (AguaL.heap l) -> MinimumTable (layoutTable G) l ->
  functionResults c f=resultCount callee -> (tempsS (allocation c) (resultCount c) (AguaL.Call xs f args)<=budget)%nat ->
  CallRoom G d -> UncheckedSpace G callee stacks f fd (callState d (W 0)) -> (U (regs d R14)<=Z.of_nat fuel)%Z ->
  forall k entry K,
  Segment prog k (compileS c path (AguaL.Call xs f args)) ->
  Segment prog entry (compileFunction (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks f fd) ->
  StatementConts G c F budget d (AguaL.step p (AguaL.exec p fuel) (AguaL.Call xs f args) l) h
    (k+List.length (compileS c path (AguaL.Call xs f args))) K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Proof.
  intros stacks callee Functions Program L Before Alloc Tier WF Lookup Domain Minimum Results Budget Room Space Fuel k entry K Code Body Conts.
  rewrite call_argument_temps in Budget.
  pose proof (proj1 (proj2 (proj2 (@call_wf_parts p (localsCount c) (layoutTable G) xs f args WF)))) as ArgsWF.
  assert (Prefix:Segment prog k (callPrefix c args)).
  { rewrite call_code in Code; eapply segment_app_left; exact Code. }
  destruct (AguaL.evalArgs args l) as [vs|err] eqn:Args.
  - destruct (Z.eq_dec (U (regs d R14)) 0) as [Zero|Nonzero].
    + pose proof (@physical_call_prefix_exhausted G c l d F budget args vs L Before Alloc Tier ArgsWF Budget Args Zero) as Exhausted.
      eapply Exhausted; [exact Prefix|reflexivity|].
      intros u Post; eapply statement_exhausted; [exact Conts|exact Post].
    + eapply (@physical_function_call_statement_positive prog h G c path entryName xs f args fd p fuel l d F budget vs); [exact Functions|exact Program|exact L|exact Before|exact Alloc|exact Tier|exact WF|exact Lookup|
        exact Domain|exact Minimum|exact Results|exact Budget|exact Room|exact Space|exact Args|
        pose proof (U_range (regs d R14)); lia|exact Code|exact Body|exact Conts].
  - destruct (@physical_call_prefix_error G c l d F budget args err L Before Alloc Tier ArgsWF Budget Args) as [Error Failed].
    eapply Failed; [exact Prefix|reflexivity|].
    intros u [_ Post]; eapply statement_error; [exact Conts|eapply call_source_argument_error; exact Args|subst err; apply plain_bounds|exact Post].
Qed.
Print Assumptions physical_function_call_complete.
End AguaLPhysicalFunctionCallComplete.
