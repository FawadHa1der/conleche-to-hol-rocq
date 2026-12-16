(** Zero comparison without a closed scratch tier. The load, branch,
    and call proofs follow the corresponding AguaLLevel modules. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import SetTheory Syntax LevelCompare X64Words AguaL AguaLStage
  AguaLArenaNameGraph AguaLArenaNameLevelInvariant AguaLArenaLevelGraph AguaLArenaLevelNodeGraph
  AguaLFrontNameMeaning AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning
  AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape AguaLRuntimeSelectedReturn
  AguaLLevelSimplifyContract AguaLLevelSubstCode AguaLLevelSubstContract AguaLLevelSubstCalls
  AguaLFirstCallAccepted AguaLArenaHandleTagTable AguaLRuntimeLevelView AguaLLevelCombineCode
  AguaLLevelSimplifyCode AguaLLevelSimplify AguaLLevelSubsimpCode AguaLLevelZeroSemantics.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelInvariant
  AguaLArenaLevelGraph AguaLArenaLevelNodeGraph AguaLFrontNameMeaning AguaLTemporaryLevelCode
  AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape
  AguaLRuntimeSelectedReturn AguaLLevelSimplifyContract AguaLLevelSubstCode
  AguaLLevelSubstContract AguaLLevelSubstCalls AguaLFirstCallAccepted AguaLArenaHandleTagTable
  AguaLRuntimeLevelView AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSimplify
  AguaLLevelSubsimpCode AguaLLevelZeroSemantics.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelOpenSubst.
Local Opaque invoke exec.

(** Matching parameter handles need not characterize semantic name
    equality here. A physical substitution either keeps the parameter
    or replaces it. If the replacement is itself nonzero, neither
    choice can turn a nonzero parameter into a universally zero level.
    We also need exact preservation of the literal right operand. *)
Definition ReflectsZero value replacement actual :=
  (value = Syntax.LZero -> actual = Syntax.LZero) /\
  (~ LevelZero replacement -> LevelZero actual -> LevelZero value).

Lemma same value replacement : ReflectsZero value replacement value.
Proof. split; [exact (fun h => h)|exact (fun _ h => h)]. Qed.

Lemma replaced name replacement :
  ReflectsZero (Syntax.LParam name) replacement replacement.
Proof. split; [discriminate|intros Nonzero Zero; contradiction]. Qed.

Lemma succ_not_zero a : ~ LevelZero (Syntax.LSucc a).
Proof. intro Zero. specialize (Zero (fun _ => 0%nat)). discriminate. Qed.

Lemma succ a replacement b :
  ReflectsZero (Syntax.LSucc a) replacement (Syntax.LSucc b).
Proof.
  split; [discriminate|]. intros _ Zero. exfalso. exact (succ_not_zero b Zero).
Qed.

Lemma max_zero a b :
  LevelZero (Syntax.LMax a b) <-> LevelZero a /\ LevelZero b.
Proof.
  unfold LevelZero. split.
  - intro Zero. split; intro phi; specialize (Zero phi);
      cbn [Syntax.Level_eval] in Zero; lia.
  - intros [A B] phi. cbn [Syntax.Level_eval]. rewrite A,B. reflexivity.
Qed.

Lemma imax_zero a b :
  LevelZero (Syntax.LIMax a b) <-> LevelZero b.
Proof.
  unfold LevelZero. split.
  - intros Zero phi. specialize (Zero phi). cbn [Syntax.Level_eval] in Zero.
    unfold SetTheory.imaxNat in Zero. destruct (Syntax.Level_eval phi b); lia.
  - intros Zero phi. cbn [Syntax.Level_eval]. rewrite Zero. reflexivity.
Qed.

Lemma max_children a b replacement x y :
  ReflectsZero a replacement x -> ReflectsZero b replacement y ->
  ReflectsZero (Syntax.LMax a b) replacement (Syntax.LMax x y).
Proof.
  intros [_ Left] [_ Right]. split; [discriminate|]. intros Nonzero Zero.
  destruct (proj1 (max_zero x y) Zero) as [A B].
  exact (proj2 (max_zero a b) (conj (Left Nonzero A) (Right Nonzero B))).
Qed.

Lemma imax_children a b replacement x y :
  ReflectsZero b replacement y ->
  ReflectsZero (Syntax.LIMax a b) replacement (Syntax.LIMax x y).
Proof.
  intros [_ Right]. split; [discriminate|]. intros Nonzero Zero.
  exact (proj2 (imax_zero a b) (Right Nonzero (proj1 (imax_zero x y) Zero))).
Qed.

Lemma simplified value replacement result :
  ReflectsZero value replacement result ->
  ReflectsZero value replacement (Syntax.Level_simplify result).
Proof.
  intros [Literal Reflect]. split.
  - intro Zero. rewrite (Literal Zero). reflexivity.
  - intros Nonzero Zero.
    exact (Reflect Nonzero (proj1 (level_zero_simplified result) Zero)).
Qed.

Definition Transformed levels m handle value replacement :=
  exists actual, RuntimeLevelRead levels m handle actual /\
    ReflectsZero value replacement actual.

Definition OpenSubst p fuel names levels :=
  forall s input parameter replacement value name result returned final,
    NameLevelInvariant names levels (heap s) ->
    RuntimeLevelRead levels (heap s) input value ->
    FrontNameMeaning (heap s) parameter name ->
    RuntimeLevelRead levels (heap s) replacement result ->
    invoke p (exec p fuel) "lv_subst" [input;parameter;replacement] s = Ok (returned,final) ->
    RuntimeLevelGrowth (heap s) (heap final) /\
      exists handle, returned = [handle] /\ Transformed levels (heap final) handle value result.

Lemma parameter_step p k levels s name replacement signal final :
  RuntimeLevelRead levels (heap s) (locals s 0) (Syntax.LParam name) ->
  RuntimeLevelRead levels (heap s) (locals s 2) replacement ->
  step p k levelSubstParameter s = Ok (signal,final) ->
  RuntimeLevelGrowth (heap s) (heap final) /\
  exists handle, signal = Returned [handle] /\
    Transformed levels (heap final) handle (Syntax.LParam name) replacement.
Proof.
  intros Input Replacement Run.
  unfold levelSubstParameter in Run.
  cbn [step evalC evalCmp evalE evalArgs bind] in Run.
  destruct (X64Words.eqb (locals s 4) (locals s 1)); cbn [bind] in Run.
  all: injection Run as Signal Final; subst signal final; split; [apply runtime_growth_refl|].
  - exists (locals s 2). split; [reflexivity|].
    exists replacement. exact (conj Replacement (replaced name replacement)).
  - exists (locals s 0). split; [reflexivity|].
    exists (Syntax.LParam name). exact (conj Input (same _ _)).
Qed.

(** Adapted from [AguaLLevelSubstSecond]. *)
Theorem level_subst_second p fuel names levels s isMax a b name replacement signal final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->OpenSubst p fuel names levels->NameLevelInvariant names levels(heap s)->
 Transformed levels(heap s)(locals s 6)a replacement->RuntimeLevelRead levels(heap s)(locals s 5)b->
 FrontNameMeaning(heap s)(locals s 1)name->RuntimeLevelRead levels(heap s)(locals s 2)replacement->locals s 3=W(binaryTag isMax)->
 step p(exec p fuel)levelSubstSecond s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\Transformed levels(heap final)handle(binarySource isMax a b)replacement.
Proof.
 intros Lookup Recursive State (x & Left & A) Right Target Replacement Tag Run.
 destruct(runtime_call_sequence p(exec p fuel)[7%nat]"lv_subst"[Var 5;Var 1;Var 2]_ s[locals s 5;locals s 1;locals s 2]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 destruct(Recursive s(locals s 5)(locals s 1)(locals s 2)b name replacement values after State Right Target Replacement Call)
 as[First[child[Values[y[Read B]]]]].
 pose proof(runtime_growth_shared_invariant _ _ _ _ State First)as After.
 pose proof(runtime_growth_read_invariant _ _ _ _ State First _ _ Left)as Retained.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,Retained,Tail;subst registers.
 destruct isMax;cbn[binaryTag]in Tag;cbn[binarySource].
 - assert(Words:levelNodeValues(NodeMax(locals s 6)child)=[locals(setLocs(AguaL.State memory(locals s))[7%nat][child])3;locals(setLocs(AguaL.State memory(locals s))[7%nat][child])6;locals(setLocs(AguaL.State memory(locals s))[7%nat][child])7]).
   { cbn[levelNodeValues setLocs setLoc locals Nat.eqb hd tl];rewrite Tag;reflexivity. }
   assert(Meaning:LevelNodeMeaning levels memory(NodeMax(locals s 6)child)(Syntax.LMax x y))by(exists x, y;auto).
   destruct(level_subst_allocate_node_invariant p fuel names levels(setLocs(AguaL.State memory(locals s))[7%nat][child])(NodeMax(locals s 6)child)_(signal)final Lookup After Words Meaning Tail)as[Second[handle[Signal Result]]].
   split;[exact(runtime_growth_trans _ _ _ First Second)|].
   exists handle;split;[exact Signal|].
   exists(Syntax.LMax x y);exact(conj Result (max_children a b replacement x y A B)).
 - assert(Words:levelNodeValues(NodeIMax(locals s 6)child)=[locals(setLocs(AguaL.State memory(locals s))[7%nat][child])3;locals(setLocs(AguaL.State memory(locals s))[7%nat][child])6;locals(setLocs(AguaL.State memory(locals s))[7%nat][child])7]).
   { cbn[levelNodeValues setLocs setLoc locals Nat.eqb hd tl];rewrite Tag;reflexivity. }
   assert(Meaning:LevelNodeMeaning levels memory(NodeIMax(locals s 6)child)(Syntax.LIMax x y))by(exists x, y;auto).
   destruct(level_subst_allocate_node_invariant p fuel names levels(setLocs(AguaL.State memory(locals s))[7%nat][child])(NodeIMax(locals s 6)child)_(signal)final Lookup After Words Meaning Tail)as[Second[handle[Signal Result]]].
   split;[exact(runtime_growth_trans _ _ _ First Second)|].
   exists handle;split;[exact Signal|].
   exists(Syntax.LIMax x y);exact(conj Result (imax_children a b replacement x y B)).
Qed.

(** Adapted from [AguaLLevelSubstFirst]. *)
Theorem level_subst_first_successor p fuel names levels s value name replacement signal final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->OpenSubst p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 4)value->FrontNameMeaning(heap s)(locals s 1)name->RuntimeLevelRead levels(heap s)(locals s 2)replacement->locals s 3=W 1->
 step p(exec p fuel)levelSubstFirst s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\Transformed levels(heap final)handle(Syntax.LSucc value)replacement.
Proof.
 intros Lookup Recursive State Input Target Replacement Tag Run.
 destruct(runtime_call_sequence p(exec p fuel)[6%nat]"lv_subst"[Var 4;Var 1;Var 2]_ s[locals s 4;locals s 1;locals s 2]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 destruct(Recursive s(locals s 4)(locals s 1)(locals s 2)value name replacement values after State Input Target Replacement Call)as[First[child[Values[actual[Read _]]]]].
 pose proof(runtime_growth_shared_invariant _ _ _ _ State First)as After.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,Tail;subst registers.
 assert(Selected:evalC(Compare Eq(Var 3)(Const(W 1)))(setLocs(AguaL.State memory(locals s))[6%nat][child])=Ok true).
 { cbn[evalC evalCmp evalE bind setLocs setLoc locals Nat.eqb hd tl];rewrite Tag;reflexivity. }
 assert(Branch:forall result after,
  step p(exec p fuel)levelSubstSuccessor(setLocs(AguaL.State memory(locals s))[6%nat][child])=Ok(result,after)->
  exists values,result=Returned values/\(RuntimeLevelGrowth memory(heap after)/\exists handle,values=[handle]/\RuntimeLevelRead levels(heap after)handle(Syntax.LSucc actual))).
 { intros result after Branch.
   destruct(level_subst_successor_invariant p fuel names levels(setLocs(AguaL.State memory(locals s))[6%nat][child]) actual result after Lookup After Read Branch)
   as[Growth[handle[Result Meaning]]].
   exists[handle];split;[exact Result|split;[exact Growth|exists handle;auto]]. }
 destruct(runtime_selected_return p(exec p fuel)_ _ _ _ signal final
  (fun after values=>RuntimeLevelGrowth memory(heap after)/\exists handle,values=[handle]/\RuntimeLevelRead levels(heap after)handle(Syntax.LSucc actual))Selected Branch Tail)
 as[values[Signal[Second[handle[Values Result]]]]].
 subst values;split;[exact(runtime_growth_trans _ _ _ First Second)|].
 exists handle;split;[exact Signal|].
 exists (Syntax.LSucc actual);exact (conj Result (succ value replacement actual)).
Qed.
Theorem level_subst_first_binary p fuel names levels s isMax a b name replacement signal final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->OpenSubst p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 4)a->RuntimeLevelRead levels(heap s)(locals s 5)b->
 FrontNameMeaning(heap s)(locals s 1)name->RuntimeLevelRead levels(heap s)(locals s 2)replacement->locals s 3=W(binaryTag isMax)->
 step p(exec p fuel)levelSubstFirst s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\Transformed levels(heap final)handle(binarySource isMax a b)replacement.
Proof.
 intros Lookup Recursive State Left Right Target Replacement Tag Run.
 destruct(runtime_call_sequence p(exec p fuel)[6%nat]"lv_subst"[Var 4;Var 1;Var 2]_ s[locals s 4;locals s 1;locals s 2]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 destruct(Recursive s(locals s 4)(locals s 1)(locals s 2)a name replacement values after State Left Target Replacement Call)
 as[First[child[Values Read]]].
 pose proof(runtime_growth_shared_invariant _ _ _ _ State First)as After.
 pose proof(runtime_growth_read_invariant _ _ _ _ State First _ _ Right)as RetainedRight.
 pose proof(runtime_growth_read_invariant _ _ _ _ State First _ _ Replacement)as RetainedReplacement.
 pose proof(runtime_growth_name_invariant _ _ _ _ _ _ State First Target)as RetainedTarget.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,RetainedRight,RetainedReplacement,RetainedTarget,Tail;subst registers.
 apply runtime_skip_branch in Tail.
 - destruct(level_subst_second p fuel names levels(setLocs(AguaL.State memory(locals s))[6%nat][child])isMax a b name replacement signal final Lookup Recursive After Read RetainedRight RetainedTarget RetainedReplacement Tag Tail)
   as[Second Result].
   split;[exact(runtime_growth_trans _ _ _ First Second)|exact Result].
 - cbn[evalC evalCmp evalE bind setLocs setLoc locals Nat.eqb hd tl];rewrite Tag;destruct isMax;reflexivity.
Qed.

(** Adapted from [AguaLLevelSubst]. *)
Theorem level_subst_body p fuel names levels s value name replacement signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->
 OpenSubst p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 0)value->FrontNameMeaning(heap s)(locals s 1)name->RuntimeLevelRead levels(heap s)(locals s 2)replacement->
 step p(exec p fuel)levelSubstBody s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\Transformed levels(heap final)handle value replacement.
Proof.
 intros NodeLookup Lookup Recursive State Input Target Replacement Run.
 destruct(runtime_call_sequence p(exec p fuel)[3%nat;4%nat;5%nat]"lv_node"[Var 0]_ s[locals s 0]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 0)value values after NodeLookup(invariant_levels _ _ _ State)Input Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values;destruct value as[|child|a b|a b|parameterName];cbn[sourceLevelTag RuntimeLevelPayload]in Tail,Fields.
 - apply runtime_immediate_return with(values:=[locals s 0])in Tail;[|reflexivity|reflexivity].
   destruct Tail as[Signal Final];subst final;cbn[heap];split;[apply runtime_growth_refl|exists(locals s 0);split;[exact Signal|]].
   exists Syntax.LZero;exact (conj Input (same _ _)).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_subst_first_successor p fuel names levels(setLocs s[3%nat;4%nat;5%nat][W 1;lhs;rhs])child name replacement signal final Lookup Recursive State(proj1 Fields)Target Replacement eq_refl Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_subst_first_binary p fuel names levels(setLocs s[3%nat;4%nat;5%nat][W 2;lhs;rhs])true a b name replacement signal final Lookup Recursive State(proj1 Fields)(proj2 Fields)Target Replacement eq_refl Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_subst_first_binary p fuel names levels(setLocs s[3%nat;4%nat;5%nat][W 3;lhs;rhs])false a b name replacement signal final Lookup Recursive State(proj1 Fields)(proj2 Fields)Target Replacement eq_refl Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   assert(Branch:forall result after,
    step p(exec p fuel)levelSubstParameter(setLocs s[3%nat;4%nat;5%nat][W 4;lhs;rhs])=Ok(result,after)->
    exists values,result=Returned values/\(RuntimeLevelGrowth(heap s)(heap after)/\exists handle,values=[handle]/\Transformed levels(heap after)handle(Syntax.LParam parameterName)replacement)).
   { intros result after Branch.
     destruct(parameter_step p(exec p fuel)levels(setLocs s[3%nat;4%nat;5%nat][W 4;lhs;rhs])parameterName replacement result after Input Replacement Branch)
     as[Growth[handle[Result Meaning]]].
     exists[handle];split;[exact Result|split;[exact Growth|exists handle;auto]]. }
   destruct(runtime_selected_return p(exec p fuel)(Compare Eq(Var 3)(Const(W 4)))levelSubstParameter levelSubstFirst(setLocs s[3%nat;4%nat;5%nat][W 4;lhs;rhs])signal final
    (fun after values=>RuntimeLevelGrowth(heap s)(heap after)/\exists handle,values=[handle]/\Transformed levels(heap after)handle(Syntax.LParam parameterName)replacement)eq_refl Branch Tail)
   as[values[Signal[Growth[handle[Values Read]]]]].
   subst values;split;[exact Growth|exists handle;auto].
Qed.
Theorem level_subst p:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_subst"=Some exactLevelSubst->
 forall fuel names levels,OpenSubst p fuel names levels.
Proof.
 intros NodeLookup AllocLookup Lookup;induction fuel as[|fuel IH];intros names levels s input parameter replacement value name result returned final State Input Target Replacement Run.
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - apply invoke_body with(fd:=exactLevelSubst)in Run;[|exact Lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   rewrite exec_unroll in Body;change(body exactLevelSubst)with levelSubstBody in Body.
   destruct(level_subst_body p fuel names levels(AguaL.State(heap s)(localsInit[input;parameter;replacement]))value name result signal last NodeLookup AllocLookup(IH names levels)State Input Target Replacement Body)
   as[Growth[handle[Signal Read]]].
   subst signal final;cbn[heap retVal]in Growth,Read,Returned|-*;split;[exact Growth|exists handle;auto].
Qed.

(** Adapted from [AguaLLevelSubsimp]. *)
Theorem level_subsimp_body p fuel names levels s value name replacement signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->
 NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 0)value->FrontNameMeaning(heap s)(locals s 1)name->RuntimeLevelRead levels(heap s)(locals s 2)replacement->
 step p(exec p fuel)levelSubsimpBody s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\Transformed levels(heap final)handle value replacement.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup State Input Target Replacement Run.
 destruct(runtime_call_sequence p(exec p fuel)[3%nat]"lv_subst"[Var 0;Var 1;Var 2]_ s[locals s 0;locals s 1;locals s 2]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(level_subst p NodeLookup AllocLookup SubstLookup fuel names levels s(locals s 0)(locals s 1)(locals s 2)value name replacement values after State Input Target Replacement Call)
 as[First[child[Values[actual[Read Sound]]]]].
 pose proof(runtime_growth_shared_invariant _ _ _ _ State First)as After;subst values.
 destruct(runtime_call_sequence p(exec p fuel)[3%nat]"lv_simp"[Var 3](Return[Var 3])(setLocs after[3%nat][child])[child]signal final eq_refl Tail)
 as[values[last[Call2 Tail2]]].
 destruct(level_simplify_invariant p NodeLookup AllocLookup CombineLookup SimplifyLookup fuel names levels(setLocs after[3%nat][child])child actual values last After Read Call2)
 as[Second[handle[Values Result]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail2.
 injection Tail2 as Signal Final;subst signal final;cbn[heap].
 split;[exact(runtime_growth_trans _ _ _ First Second)|].
 exists handle;split;[reflexivity|].
 exists (Syntax.Level_simplify actual);exact (conj Result (simplified _ _ _ Sound)).
Qed.
Theorem level_subsimp p fuel names levels s input parameter replacement value name result returned final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->
 NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)input value->FrontNameMeaning(heap s)parameter name->RuntimeLevelRead levels(heap s)replacement result->
 invoke p(exec p fuel)"lv_subsimp"[input;parameter;replacement]s=Ok(returned,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,returned=[handle]/\Transformed levels(heap final)handle value result.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup Lookup State Input Target Replacement Run.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactLevelSubsimp)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactLevelSubsimp)with levelSubsimpBody in Body.
 destruct(level_subsimp_body p fuel names levels(AguaL.State(heap s)(localsInit[input;parameter;replacement]))value name result signal last NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup State Input Target Replacement Body)
 as[Growth[handle[Signal Read]]].
 subst signal final;cbn[heap retVal]in Growth,Read,Returned|-*;split;[exact Growth|exists handle;auto].
Qed.
End AguaLLevelOpenSubst.
Print Assumptions
  AguaLLevelOpenSubst.parameter_step
  AguaLLevelOpenSubst.level_subst
  AguaLLevelOpenSubst.level_subsimp.
