(** Full emitted Call composition under the function source-fuel induction
    hypothesis, including local/result restoration and all callee exits. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare X64CallHoare
  AguaL AguaLBceState AguaLAllocationUses AguaLCompileContext AguaLCompileStmt AguaLCompileFunction AguaLCompilerWF AguaLWFFunctionResults
  AguaLTable AguaLInitialFlow AguaLDeclaredHeap AguaLArgsErrors AguaLReturnFallback AguaLCallArguments AguaLCallFuel AguaLCallResults AguaLTightCallArguments AguaLWFCallFacts
  AguaLCallSource AguaLCallCode AguaLLocalState AguaLFramedState AguaLControlFrame AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost AguaLStatementContract
  AguaLPhysicalGlobalState AguaLPhysicalCallPush AguaLPhysicalCallSpace AguaLNoCallFunctionComplete AguaLPhysicalCallPrefix
  AguaLPhysicalLeafCallLocals AguaLPhysicalFunctionCall AguaLFunctionSimulation AguaLFunctionTrees AguaLProgramFunctionFacts AguaLPhysicalCallResults AguaLPhysicalCallState.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare X64CallHoare
  AguaLBceState AguaLAllocationUses AguaLCompileContext AguaLCompileStmt AguaLCompileFunction AguaLCompilerWF AguaLWFFunctionResults
  AguaLTable AguaLInitialFlow AguaLDeclaredHeap AguaLArgsErrors AguaLReturnFallback AguaLCallArguments AguaLCallFuel AguaLCallResults AguaLTightCallArguments AguaLWFCallFacts
  AguaLCallSource AguaLCallCode AguaLLocalState AguaLFramedState AguaLControlFrame AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost AguaLStatementContract
  AguaLPhysicalGlobalState AguaLPhysicalCallPush AguaLPhysicalCallSpace AguaLNoCallFunctionComplete AguaLPhysicalCallPrefix
  AguaLPhysicalLeafCallLocals AguaLPhysicalFunctionCall AguaLFunctionSimulation AguaLFunctionTrees AguaLProgramFunctionFacts AguaLPhysicalCallResults AguaLPhysicalCallState.
Set Implicit Arguments.
Module AguaLPhysicalFunctionCallStatement.
Local Opaque callState.
Theorem physical_function_call_statement_positive prog (h:Host prog) G c path entryName xs f args fd p fuel l d F budget vs :
  let stacks:=stackTable entryName p in
  let callee:=functionContext (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks f fd in
  FunctionSimAt h G p entryName fuel -> programWF (layoutTable G) p=true -> LayoutOk G -> FramedState G c l d F budget -> allocation c=[] -> tierVariable c=None ->
  stmtWF p (localsCount c) (layoutTable G) (AguaL.Call xs f args)=true -> AguaL.lookup p f=Some fd ->
  DeclaredHeap (layoutTable G) (AguaL.heap l) -> MinimumTable (layoutTable G) l ->
  functionResults c f=resultCount callee -> (callArgumentTemps args<=budget)%nat ->
  CallRoom G d -> UncheckedSpace G callee stacks f fd (callState d (W 0)) ->
  AguaL.evalArgs args l=AguaL.Ok vs -> (0<U (regs d R14)<=Z.of_nat fuel)%Z ->
  forall k entry K,
  Segment prog k (compileS c path (AguaL.Call xs f args)) ->
  Segment prog entry (compileFunction (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks f fd) ->
  StatementConts G c F budget d (AguaL.step p (AguaL.exec p fuel) (AguaL.Call xs f args) l) h
    (k+List.length (compileS c path (AguaL.Call xs f args))) K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Proof.
  intros stacks callee Functions Program L Before Alloc Tier WF Lookup Domain Minimum Results Budget Room Space Args [Positive Fuel] k entry K Code Body Conts.
  pose proof (@program_function_wf p (layoutTable G) f fd Program Lookup) as CalleeWF.
  destruct (@call_wf_parts p (localsCount c) (layoutTable G) xs f args WF) as [Names [_ [ArgsWF [actual [Found Arity]]]]].
  rewrite Lookup in Found; inversion Found; subst actual.
  assert (ArgCount:List.length args=List.length vs) by (symmetry; eapply evalArgs_length,Args).
  assert (Count:(resultCount callee<=nres (layoutTable G))%nat) by (apply (@function_results_wf p (layoutTable G) fd CalleeWF)).
  assert (Parts:Segment prog k (callPrefix c args++([Instruction (Call (functionLabel f))]++transferResults c xs (resultCount callee)))).
  { rewrite <-Results,<-(call_code c path xs f args); exact Code. }
  pose proof (@physical_call_prefix G c l d F budget args vs L Before Alloc Tier ArgsWF Budget Args Positive) as Prefix.
  eapply Prefix; [eapply segment_app_left; exact Parts|reflexivity|].
  intros mid [Values [Prepared [PrefixPost Burn]]].
  pose proof (@segment_app_right _ _ _ _ Parts) as Suffix.
  set (site:=k+List.length (callPrefix c args)).
  assert (CallSite:Segment prog site [Instruction (Call (functionLabel f))]) by (eapply segment_app_left; exact Suffix).
  assert (ResultCode:Segment prog (Datatypes.S site) (transferResults c xs (resultCount callee))).
  { replace (Datatypes.S site) with (site+List.length [Instruction (Call (functionLabel f))])%nat by (cbn; lia).
    eapply segment_app_right; exact Suffix. }
  eapply (@physical_function_call prog h site entry G c entryName f fd p fuel l mid args vs F budget K).
  - exact Functions.
  - exact Lookup.
  - exact L.
  - exact Prepared.
  - exact Alloc.
  - exact Domain.
  - exact Minimum.
  - exact (framed_table Prepared).
  - exact (framed_bounds Prepared).
  - eapply call_room_post; [exact PrefixPost|exact Room].
  - exact (framed_temps_fit Prepared).
  - exact ArgCount.
  - rewrite <-ArgCount; exact Arity.
  - intro Stack; rewrite <-ArgCount; eapply call_stack_argument_count; [exact Stack|exact Budget].
  - exact Values.
  - eapply call_unchecked_post; [exact PrefixPost|exact Space].
  - rewrite Burn; lia.
  - exact CallSite.
  - exact Body.
  - constructor.
    + intros signal t returned Run Memory Post Locals Out.
      pose proof (@call_source_success p fuel xs f args fd l vs signal t Lookup Args Run) as Source.
      assert (ReturnedPost:SPost G F d returned) by (eapply spost_trans; [exact PrefixPost|exact Post]).
      pose proof (@physical_call_results G c callee (AguaL.State (AguaL.heap t) (AguaL.locals l)) returned F xs (AguaL.retVal signal)
        L Memory (framed_projection Before) ltac:(unfold callee; cbn; symmetry; exact (framed_projection Before))
        ltac:(rewrite (sp_table ReturnedPost); exact (framed_table Before))
        (@spost_frame_bounds G F d returned (framed_bounds Before) ReturnedPost) (framed_slots_fit Before) (framed_locals_fit Before)
        Alloc Locals Names Count Out) as Transfer.
      eapply Transfer; [exact ResultCode|reflexivity|].
      intros u [Memory' [Locals' CopyPost]].
      assert (Total:SPost G F d u) by (eapply spost_trans; [exact ReturnedPost|exact CopyPost]).
      assert (Memory'':MemRel G (AguaL.heap (AguaL.setLocs (AguaL.State (AguaL.heap t) (AguaL.locals l)) xs (AguaL.retVal signal))) (dmem u)).
      { rewrite setLocs_heap; exact Memory'. }
      pose proof (@physical_call_state G c p fuel xs f args l _ d u F budget L Before Alloc Tier Source Memory'' Locals' Total) as After.
      replace (Datatypes.S site+List.length (transferResults c xs (resultCount callee)))%nat with
        (k+List.length (compileS c path (AguaL.Call xs f args)))%nat.
      * eapply statement_normal; [exact Conts|exact Source| |exact Total].
        exact (@framed_control_frame G _ _ _ F budget After).
      * rewrite call_code,Results,!app_length; cbn [List.length]; unfold site; lia.
    + intros err u Run Plain Post; eapply statement_error; [exact Conts|eapply call_source_error; [exact Lookup|exact Args|exact Run]|exact Plain|].
      eapply spost_trans_g; [exact PrefixPost|exact Post].
    + intros value u Run Post Value; eapply statement_abort; [exact Conts|eapply call_source_error; [exact Lookup|exact Args|exact Run]| |exact Value].
      eapply spost_trans_g; [exact PrefixPost|exact Post].
    + intros u Post; eapply statement_exhausted; [exact Conts|].
      eapply spost_trans_g; [exact PrefixPost|exact Post].
Qed.
Print Assumptions physical_function_call_statement_positive.
End AguaLPhysicalFunctionCallStatement.
