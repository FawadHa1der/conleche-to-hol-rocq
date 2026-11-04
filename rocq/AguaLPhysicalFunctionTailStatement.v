(** Exact optimized tail statement under the smaller-fuel function
    induction hypothesis, with real argument/fuel/frame/JMP instructions. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare
  AguaL AguaLBceState AguaLAllocationUses AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLCompileFunction AguaLFunctionTrees
  AguaLCompilerWF AguaLActualTemps AguaLTable AguaLInitialFlow AguaLDeclaredHeap AguaLReturnFallback AguaLWFCallFacts
  AguaLCallArguments AguaLCallFuel AguaLTightCallArguments AguaLFramedState AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost AguaLStatementContract
  AguaLCallAllowance AguaLPhysicalCallPrefix AguaLTailCodeFacts AguaLTailSource AguaLTailSourceErrors AguaLTailCallContract AguaLPhysicalFunctionTail AguaLFunctionSimulation.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare
  AguaLBceState AguaLAllocationUses AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLCompileFunction AguaLFunctionTrees
  AguaLCompilerWF AguaLActualTemps AguaLTable AguaLInitialFlow AguaLDeclaredHeap AguaLReturnFallback AguaLWFCallFacts
  AguaLCallArguments AguaLCallFuel AguaLTightCallArguments AguaLFramedState AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost AguaLStatementContract
  AguaLCallAllowance AguaLPhysicalCallPrefix AguaLTailCodeFacts AguaLTailSource AguaLTailSourceErrors AguaLTailCallContract AguaLPhysicalFunctionTail AguaLFunctionSimulation.
Set Implicit Arguments.
Module AguaLPhysicalFunctionTailStatement.
Theorem physical_function_tail_statement_positive prog (h:Host prog) G c path entryName xs f args es code fd p fuel l d F budget vs :
  let stacks:=stackTable entryName p in
  let callee:=functionContext (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks f fd in
  FunctionSimAt h G p entryName fuel -> LayoutOk G -> FramedState G c l d F budget -> allocation c=[] -> tierVariable c=None ->
  stmtWF p (localsCount c) (layoutTable G) (AguaL.Call xs f args)=true -> AguaL.lookup p f=Some fd ->
  DeclaredHeap (layoutTable G) (AguaL.heap l) -> MinimumTable (layoutTable G) l ->
  functionResults c f=resultCount callee -> (callArgumentTemps args<=budget)%nat ->
  CallAllowance G c d -> (stackOf stacks f<=stackNeed c)%nat ->
  tailCode c (AguaL.Call xs f args) (AguaL.Return es)=Some code ->
  AguaL.evalArgs args l=AguaL.Ok vs -> (0<U (regs d R14)<=Z.of_nat fuel)%Z ->
  forall k entry K,
  Segment prog k (compileS c path (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es))) ->
  Segment prog entry (compileFunction (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks f fd) ->
  StatementConts G c F budget d (AguaL.step p (AguaL.exec p fuel) (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es)) l) h
    (k+List.length (compileS c path (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es)))) K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Proof.
  intros stacks callee Functions L Before Alloc Tier WF Lookup Domain Minimum Results Budget Allowance Need Selected Args [Positive Fuel] k entry K Code Body Conts.
  destruct (@tail_call_parts c xs f args es code Selected) as [Fw [Frame [Vars [Unique [Length [Count [Register Factor]]]]]]].
  destruct (statement_tail Conts Frame) as [Size Exit]; subst Fw.
  destruct (@call_wf_parts p (localsCount c) (layoutTable G) xs f args WF) as [_ [_ [ArgsWF [actual [Found Arity]]]]].
  rewrite Lookup in Found; inversion Found; subst actual.
  assert (ArgCount:List.length args=List.length vs) by (symmetry; eapply evalArgs_length,Args).
  cbn [compileS] in Code.
  rewrite Selected,Factor in Code.
  pose proof (@physical_call_prefix G c l d F budget args vs L Before Alloc Tier ArgsWF Budget Args Positive) as Prefix.
  eapply Prefix; [eapply segment_app_left; exact Code|reflexivity|].
  intros mid [Values [Prepared [PrefixPost Burn]]].
  eapply (@physical_function_tail prog h (k+List.length (callPrefix c args)) entry G c entryName f fd p fuel l mid args vs F budget K).
  - exact Functions.
  - exact Lookup.
  - exact L.
  - exact Prepared.
  - exact Domain.
  - exact Minimum.
  - exact Register.
  - exact ArgCount.
  - rewrite <-ArgCount; exact Arity.
  - exact Values.
  - eapply allowance_post; [reflexivity|exact PrefixPost|exact Allowance].
  - exact Need.
  - change (resultCount c<=resultCount callee)%nat; rewrite <-Results; exact Count.
  - rewrite Burn; lia.
  - eapply segment_app_right; exact Code.
  - exact Body.
  - constructor.
    + intros signal t u target Run Memory Post Out Return.
      pose proof (@tail_source_success p fuel xs f args es fd l vs signal t Lookup Args Vars Unique Run) as Source.
      rewrite Length in Source; eapply Exit; [exact Source| | |exact Out|].
      * rewrite setLocs_heap; exact Memory.
      * eapply spost_trans_t; [exact PrefixPost|exact Post].
      * rewrite (spost_top PrefixPost) in Return; exact Return.
    + intros err u Run Plain Post; eapply statement_error; [exact Conts|eapply tail_source_error; [exact Lookup|exact Args|exact Run]|exact Plain|].
      eapply spost_trans_g; [exact PrefixPost|exact Post].
    + intros value u Run Post Value; eapply statement_abort; [exact Conts|eapply tail_source_error; [exact Lookup|exact Args|exact Run]| |exact Value].
      eapply spost_trans_g; [exact PrefixPost|exact Post].
    + intros u Post; eapply statement_exhausted; [exact Conts|].
      eapply spost_trans_g; [exact PrefixPost|exact Post].
Qed.
Print Assumptions physical_function_tail_statement_positive.
End AguaLPhysicalFunctionTailStatement.
