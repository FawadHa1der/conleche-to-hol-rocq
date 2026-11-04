(** Complete optimized tail statement under the function source-fuel
    induction hypothesis, including argument errors and fuel exhaustion. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare
  AguaL AguaLAllocationUses AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLCompileFunction AguaLFunctionTrees AguaLCompilerWF AguaLActualTemps
  AguaLTable AguaLInitialFlow AguaLDeclaredHeap AguaLWFCallFacts AguaLCallFuel AguaLTightCallArguments
  AguaLFramedState AguaLPhysicalLayout AguaLStatementContract AguaLCallAllowance AguaLPhysicalCallPrefix
  AguaLTailCodeFacts AguaLTailSourceErrors AguaLPhysicalFunctionTailStatement AguaLFunctionSimulation.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare
  AguaLAllocationUses AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLCompileFunction AguaLFunctionTrees AguaLCompilerWF AguaLActualTemps
  AguaLTable AguaLInitialFlow AguaLDeclaredHeap AguaLWFCallFacts AguaLCallFuel AguaLTightCallArguments
  AguaLFramedState AguaLPhysicalLayout AguaLStatementContract AguaLCallAllowance AguaLPhysicalCallPrefix
  AguaLTailCodeFacts AguaLTailSourceErrors AguaLPhysicalFunctionTailStatement AguaLFunctionSimulation.
Set Implicit Arguments.
Module AguaLPhysicalFunctionTailComplete.
Theorem physical_function_tail_complete prog (h:Host prog) G c path entryName xs f args es code fd p fuel l d F budget :
  let stacks:=stackTable entryName p in
  let callee:=functionContext (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks f fd in
  FunctionSimAt h G p entryName fuel -> LayoutOk G -> FramedState G c l d F budget -> allocation c=[] -> tierVariable c=None ->
  stmtWF p (localsCount c) (layoutTable G) (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es))=true -> AguaL.lookup p f=Some fd ->
  DeclaredHeap (layoutTable G) (AguaL.heap l) -> MinimumTable (layoutTable G) l ->
  functionResults c f=resultCount callee ->
  (tempsS (allocation c) (resultCount c) (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es))<=budget)%nat ->
  CallAllowance G c d -> (stackOf stacks f<=stackNeed c)%nat ->
  tailCode c (AguaL.Call xs f args) (AguaL.Return es)=Some code -> (U (regs d R14)<=Z.of_nat fuel)%Z ->
  forall k entry K,
  Segment prog k (compileS c path (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es))) ->
  Segment prog entry (compileFunction (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks f fd) ->
  StatementConts G c F budget d (AguaL.step p (AguaL.exec p fuel) (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es)) l) h
    (k+List.length (compileS c path (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es)))) K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Proof.
  intros stacks callee Functions L Before Alloc Tier WF Lookup Domain Minimum Results Budget Allowance Need Selected Fuel k entry K Code Body Conts.
  apply andb_true_iff in WF; destruct WF as [CallWF ReturnWF].
  assert (Bound:(callArgumentTemps args<=budget)%nat).
  { change (Nat.max (callArgumentTemps args) (tempsS (allocation c) (resultCount c) (AguaL.Return es))<=budget)%nat in Budget; lia. }
  pose proof (proj1 (proj2 (proj2 (@call_wf_parts p (localsCount c) (layoutTable G) xs f args CallWF)))) as ArgsWF.
  assert (Prefix:Segment prog k (callPrefix c args)).
  { destruct (@tail_call_parts c xs f args es code Selected) as [Fw [_ [_ [_ [_ [_ [_ Factor]]]]]]].
    cbn [compileS] in Code; rewrite Selected,Factor in Code; eapply segment_app_left; exact Code. }
  destruct (AguaL.evalArgs args l) as [vs|err] eqn:Args.
  - destruct (Z.eq_dec (U (regs d R14)) 0) as [Zero|Nonzero].
    + pose proof (@physical_call_prefix_exhausted G c l d F budget args vs L Before Alloc Tier ArgsWF Bound Args Zero) as Exhausted.
      eapply Exhausted; [exact Prefix|reflexivity|].
      intros u Post; eapply statement_exhausted; [exact Conts|exact Post].
    + eapply (@physical_function_tail_statement_positive prog h G c path entryName xs f args es code fd p fuel l d F budget vs);
        [exact Functions|exact L|exact Before|exact Alloc|exact Tier|exact CallWF|exact Lookup|exact Domain|exact Minimum|
        exact Results|exact Bound|exact Allowance|exact Need|exact Selected|exact Args|pose proof (U_range (regs d R14)); lia|
        exact Code|exact Body|exact Conts].
  - destruct (@physical_call_prefix_error G c l d F budget args err L Before Alloc Tier ArgsWF Bound Args) as [Error Failed].
    eapply Failed; [exact Prefix|reflexivity|].
    intros u [_ Post]; eapply statement_error; [exact Conts|eapply tail_source_argument_error; exact Args|subst err; apply plain_bounds|exact Post].
Qed.
Print Assumptions physical_function_tail_complete.
End AguaLPhysicalFunctionTailComplete.
