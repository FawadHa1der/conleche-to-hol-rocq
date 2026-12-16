(** Zero comparison without a closed scratch tier. The load, branch,
    and call proofs follow the corresponding AguaLLevel modules. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameGraph
  AguaLArenaNameLevelInvariant AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth
  AguaLRuntimeSelectedReturn AguaLLevelLeqZeroContract AguaLLevelCasesCode AguaLStage
  AguaLArenaHandleTagTable AguaLFrontNameMeaning AguaLTemporaryLevelCode AguaLLevelCombineCode
  AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubstContract AguaLLevelSubsimpCode
  AguaLFirstCallAccepted AguaLArenaLevelGraph AguaLArenaLevelNodeGraph AguaLRuntimeLevelShape
  AguaLRuntimeLevelConstruction AguaLLevelZeroSemantics AguaLLevelOpenSubst.
Import ListNotations X64Words AguaL AguaLArenaNameGraph AguaLArenaNameLevelInvariant
  AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn
  AguaLLevelLeqZeroContract AguaLLevelCasesCode AguaLStage AguaLArenaHandleTagTable
  AguaLFrontNameMeaning AguaLTemporaryLevelCode AguaLLevelCombineCode AguaLLevelSimplifyCode
  AguaLLevelSubstCode AguaLLevelSubstContract AguaLLevelSubsimpCode AguaLFirstCallAccepted
  AguaLArenaLevelGraph AguaLArenaLevelNodeGraph AguaLRuntimeLevelShape
  AguaLRuntimeLevelConstruction AguaLLevelZeroSemantics AguaLLevelOpenSubst.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelOpenCases.
Local Opaque invoke exec.

(** The recursive comparison reads the current table mode and never
    needs canonical handle equality. The second call in lv_cases uses
    a successor replacement, so acceptance in that branch alone
    implies the original level was universally zero. The first call
    must still run and its growth is retained. *)
Definition OpenLeq p fuel names levels := forall s budget input zero value returned final,
  NameLevelInvariant names levels (heap s) ->
  RuntimeLevelRead levels (heap s) input value ->
  RuntimeLevelRead levels (heap s) zero Syntax.LZero ->
  invoke p (exec p fuel) "lv_leq" [budget;input;zero;W 4294967296] s = Ok (returned,final) ->
  RuntimeLevelGrowth (heap s) (heap final) /\ LevelZeroReply returned value.

Definition OpenBelow p bound names levels :=
  forall fuel, (fuel < bound)%nat -> OpenLeq p fuel names levels.

Lemma weaken p bound smaller names levels :
  (smaller <= bound)%nat -> OpenBelow p bound names levels -> OpenBelow p smaller names levels.
Proof.
  intros Bound Below fuel Less. apply Below. exact (Nat.lt_le_trans _ _ _ Less Bound).
Qed.

Definition SubstitutedReply returned value replacement :=
  exists reply, returned = [reply] /\ (reply = W 2 -> ~ LevelZero replacement -> LevelZero value).

(** Adapted from [AguaLLevelCasesAtCompare]. *)
Theorem level_cases_at_compare p fuel names levels s value signal final:
 OpenLeq p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 6)value->RuntimeLevelRead levels(heap s)(locals s 7)Syntax.LZero->locals s 4=W 4294967296->
 step p(exec p fuel)levelCasesAtCompare s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros Recursive State Input Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[6%nat]"lv_leq"[Var 0;Var 6;Var 7;Var 4](Return[Var 6])s[locals s 0;locals s 6;locals s 7;locals s 4]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 rewrite Offset in Call.
 destruct(Recursive s(locals s 0)(locals s 6)(locals s 7)value values after State Input Zero Call)
 as[Growth[reply[Values Sound]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail.
 injection Tail as Signal Final;subst signal final;cbn[heap].
 split;[exact Growth|exists[reply];split;[reflexivity|exists reply;auto]].
Qed.

(** Adapted from [AguaLLevelCasesAtRight]. *)
Theorem level_cases_at_right p fuel names levels s value name replacement signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->
 OpenLeq p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 6)value->RuntimeLevelRead levels(heap s)(locals s 3)Syntax.LZero->FrontNameMeaning(heap s)(locals s 1)name->RuntimeLevelRead levels(heap s)(locals s 5)replacement->locals s 4=W 4294967296->
 step p(exec p fuel)levelCasesAtRight s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup Recursive State Input Zero Target Replacement Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[7%nat]"lv_subsimp"[Var 3;Var 1;Var 5]_ s[locals s 3;locals s 1;locals s 5]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 destruct(level_subsimp p fuel names levels s(locals s 3)(locals s 1)(locals s 5)Syntax.LZero name replacement values after
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup State Zero Target Replacement Call)
 as[First[child[Values[actual[Read[Literal _]]]]]].
 rewrite (Literal eq_refl) in Read.
 pose proof(runtime_growth_shared_invariant _ _ _ _ State First)as After.
 pose proof(runtime_growth_read_invariant _ _ _ _ State First _ _ Input)as Retained.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,Retained,Tail;subst registers.
 destruct(level_cases_at_compare p fuel names levels(setLocs(AguaL.State memory(locals s))[7%nat][child])value signal final Recursive After Retained Read Offset Tail)
 as[Second Result].
 split;[exact(runtime_growth_trans _ _ _ First Second)|exact Result].
Qed.

(** Adapted from [AguaLLevelCasesAt]. *)
Theorem level_cases_at_body p fuel names levels s value name replacement signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->
 OpenLeq p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 2)value->RuntimeLevelRead levels(heap s)(locals s 3)Syntax.LZero->FrontNameMeaning(heap s)(locals s 1)name->RuntimeLevelRead levels(heap s)(locals s 5)replacement->locals s 4=W 4294967296->
 step p(exec p fuel)levelCasesAtBody s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\SubstitutedReply returned value replacement.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup Recursive State Input Zero Target Replacement Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[6%nat]"lv_subsimp"[Var 2;Var 1;Var 5]_ s[locals s 2;locals s 1;locals s 5]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 destruct(level_subsimp p fuel names levels s(locals s 2)(locals s 1)(locals s 5)value name replacement values after
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup State Input Target Replacement Call)
 as[First[child[Values[actual[Read[_ Reflect]]]]]].
 pose proof(runtime_growth_shared_invariant _ _ _ _ State First)as After.
 pose proof(runtime_growth_read_invariant _ _ _ _ State First _ _ Zero)as RetainedZero.
 pose proof(runtime_growth_read_invariant _ _ _ _ State First _ _ Replacement)as RetainedReplacement.
 pose proof(runtime_growth_name_invariant _ _ _ _ _ _ State First Target)as RetainedTarget.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,RetainedZero,RetainedReplacement,RetainedTarget,Tail;subst registers.
 destruct(level_cases_at_right p fuel names levels(setLocs(AguaL.State memory(locals s))[6%nat][child]) actual name replacement signal final
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup Recursive After Read RetainedZero RetainedTarget RetainedReplacement Offset Tail)
 as[Second[returned[Signal[reply[Returned Sound]]]]].
 split;[exact(runtime_growth_trans _ _ _ First Second)|].
 exists returned;split;[exact Signal|]. exists reply;split;[exact Returned|].
 intros Accepted Nonzero;exact(Reflect Nonzero (Sound Accepted)).
Qed.
Theorem level_cases_at p fuel names levels s budget parameter input zero offset replacement value name result returned final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->
 OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->FrontNameMeaning(heap s)parameter name->RuntimeLevelRead levels(heap s)replacement result->offset=W 4294967296->
 invoke p(exec p fuel)"lv_cases_at"[budget;parameter;input;zero;offset;replacement]s=Ok(returned,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\SubstitutedReply returned value result.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup Lookup Below State Input Zero Target Replacement Offset Run.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactLevelCasesAt)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactLevelCasesAt)with levelCasesAtBody in Body.
 destruct(level_cases_at_body p fuel names levels(AguaL.State(heap s)(localsInit[budget;parameter;input;zero;offset;replacement]))value name result signal last
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup(Below fuel(Nat.lt_succ_diag_r fuel))State Input Zero Target Replacement Offset Body)
 as[Growth[values[Signal Result]]].
 subst signal final;cbn[heap retVal]in Growth,Returned|-*;subst returned;split;assumption.
Qed.

(** Adapted from [AguaLLevelCasesSuccessor]. *)
Theorem level_cases_succ_compare p fuel names levels s value name signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->
 OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 2)value->RuntimeLevelRead levels(heap s)(locals s 3)Syntax.LZero->FrontNameMeaning(heap s)(locals s 1)name->RuntimeLevelRead levels(heap s)(locals s 5)(Syntax.LSucc(Syntax.LParam name))->locals s 4=W 4294967296->
 step p(exec p fuel)levelCasesSuccCompare s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Below State Input Zero Target Replacement Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[6%nat]"lv_cases_at"[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5](Return[Var 6])s[locals s 0;locals s 1;locals s 2;locals s 3;locals s 4;locals s 5]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(level_cases_at p fuel names levels s(locals s 0)(locals s 1)(locals s 2)(locals s 3)(locals s 4)(locals s 5)value name(Syntax.LSucc(Syntax.LParam name))values after
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Below State Input Zero Target Replacement Offset Call)
 as[Growth[reply[Values Sound]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail.
 injection Tail as Signal Final;subst signal final;cbn[heap].
 split;[exact Growth|exists[reply];split;[reflexivity|exists reply;split;[reflexivity|]]].
 intro Accepted;exact (Sound Accepted (succ_not_zero _)).
Qed.
Theorem level_cases_succ_allocate p fuel names levels s value name signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->
 OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 2)value->RuntimeLevelRead levels(heap s)(locals s 3)Syntax.LZero->FrontNameMeaning(heap s)(locals s 1)name->RuntimeLevelRead levels(heap s)(locals s 5)(Syntax.LParam name)->locals s 4=W 4294967296->
 step p(exec p fuel)levelCasesSuccAllocate s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Below State Input Zero Target ParameterRead Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[5%nat]"lh_mk"[Const(W 1);Var 5;Const(W 0)]_ s[W 1;locals s 5;W 0]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 assert(Meaning:LevelNodeMeaning levels(heap s)(NodeSucc(locals s 5))(Syntax.LSucc(Syntax.LParam name)))by(exists(Syntax.LParam name);auto).
 destruct(runtime_allocate_meaning_invariant p fuel names levels s(NodeSucc(locals s 5))(Syntax.LSucc(Syntax.LParam name))values after AllocLookup State Meaning Call)
 as[Locals[First[After[child[Values Read]]]]].
 pose proof(runtime_growth_read_invariant _ _ _ _ State First _ _ Input)as RetainedInput.
 pose proof(runtime_growth_read_invariant _ _ _ _ State First _ _ Zero)as RetainedZero.
 pose proof(runtime_growth_name_invariant _ _ _ _ _ _ State First Target)as RetainedTarget.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,RetainedInput,RetainedZero,RetainedTarget,Tail;subst registers.
 destruct(level_cases_succ_compare p fuel names levels(setLocs(AguaL.State memory(locals s))[5%nat][child])value name signal final
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Below After RetainedInput RetainedZero RetainedTarget Read Offset Tail)
 as[Second Result].
 split;[exact(runtime_growth_trans _ _ _ First Second)|exact Result].
Qed.
Theorem level_cases_parameter_allocate p fuel names levels s value name signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->
 OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 2)value->RuntimeLevelRead levels(heap s)(locals s 3)Syntax.LZero->FrontNameMeaning(heap s)(locals s 1)name->locals s 4=W 4294967296->
 step p(exec p fuel)levelCasesParameterAllocate s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Below State Input Zero Target Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[5%nat]"lh_mk"[Const(W 4);Var 1;Const(W 0)]_ s[W 4;locals s 1;W 0]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 assert(Meaning:LevelNodeMeaning levels(heap s)(NodeParam(locals s 1))(Syntax.LParam name))by(exists name;auto).
 destruct(runtime_allocate_meaning_invariant p fuel names levels s(NodeParam(locals s 1))(Syntax.LParam name)values after AllocLookup State Meaning Call)
 as[Locals[First[After[child[Values Read]]]]].
 pose proof(runtime_growth_read_invariant _ _ _ _ State First _ _ Input)as RetainedInput.
 pose proof(runtime_growth_read_invariant _ _ _ _ State First _ _ Zero)as RetainedZero.
 pose proof(runtime_growth_name_invariant _ _ _ _ _ _ State First Target)as RetainedTarget.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,RetainedInput,RetainedZero,RetainedTarget,Tail;subst registers.
 destruct(level_cases_succ_allocate p fuel names levels(setLocs(AguaL.State memory(locals s))[5%nat][child])value name signal final
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Below After RetainedInput RetainedZero RetainedTarget Read Offset Tail)
 as[Second Result].
 split;[exact(runtime_growth_trans _ _ _ First Second)|exact Result].
Qed.

(** Adapted from [AguaLLevelCasesZero]. *)
Theorem level_cases_zero_compare p fuel names levels s value name signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->
 OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 2)value->RuntimeLevelRead levels(heap s)(locals s 3)Syntax.LZero->FrontNameMeaning(heap s)(locals s 1)name->RuntimeLevelRead levels(heap s)(locals s 5)Syntax.LZero->locals s 4=W 4294967296->
 step p(exec p fuel)levelCasesZeroCompare s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Below State Input Zero Target Replacement Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[6%nat]"lv_cases_at"[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5]_ s[locals s 0;locals s 1;locals s 2;locals s 3;locals s 4;locals s 5]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 destruct(level_cases_at p fuel names levels s(locals s 0)(locals s 1)(locals s 2)(locals s 3)(locals s 4)(locals s 5)value name Syntax.LZero values after
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Below State Input Zero Target Replacement Offset Call)
 as[First[reply[Values _]]].
 pose proof(runtime_growth_shared_invariant _ _ _ _ State First)as After.
 pose proof(runtime_growth_read_invariant _ _ _ _ State First _ _ Input)as RetainedInput.
 pose proof(runtime_growth_read_invariant _ _ _ _ State First _ _ Zero)as RetainedZero.
 pose proof(runtime_growth_name_invariant _ _ _ _ _ _ State First Target)as RetainedTarget.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,RetainedInput,RetainedZero,RetainedTarget,Tail;subst registers.
 destruct(eqb reply(W 2))eqn:Reply.
 - apply eqb_spec in Reply;subst reply.
   apply runtime_skip_branch in Tail;[|reflexivity].
   destruct(level_cases_parameter_allocate p fuel names levels(setLocs(AguaL.State memory(locals s))[6%nat][W 2])value name signal final
   NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Below After RetainedInput RetainedZero RetainedTarget Offset Tail)
   as[Second[returned[Signal[result[Returned AcceptedSound]]]]].
   split;[exact(runtime_growth_trans _ _ _ First Second)|exists returned;split;[exact Signal|exists result;split;[exact Returned|]]].
   exact AcceptedSound.
 - assert(Selected:evalC(Compare Ne(Var 6)(Const(W 2)))(setLocs(AguaL.State memory(locals s))[6%nat][reply])=Ok true).
   { cbn[evalC evalCmp evalE bind setLocs setLoc locals Nat.eqb hd tl];rewrite Reply;reflexivity. }
   destruct(runtime_immediate_return p(exec p fuel)(Compare Ne(Var 6)(Const(W 2)))[Var 6]levelCasesParameterAllocate(setLocs(AguaL.State memory(locals s))[6%nat][reply])[reply]signal final Selected eq_refl Tail)
   as[Signal Final].
   subst final;cbn[heap];split;[exact First|exists[reply];split;[exact Signal|exists reply;split;[reflexivity|]]].
   intro Accepted;apply eqb_false in Reply;contradiction.
Qed.

(** Adapted from [AguaLLevelCases]. *)
Theorem level_cases_body p fuel names levels s value name signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->
 OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 2)value->RuntimeLevelRead levels(heap s)(locals s 3)Syntax.LZero->FrontNameMeaning(heap s)(locals s 1)name->locals s 4=W 4294967296->
 step p(exec p fuel)levelCasesBody s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Below State Input Zero Target Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[5%nat]"lh_mk"[Const(W 0);Const(W 0);Const(W 0)]_ s[W 0;W 0;W 0]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_allocate_meaning_invariant p fuel names levels s NodeZero Syntax.LZero values after AllocLookup State eq_refl Call)
 as[Locals[First[After[child[Values Read]]]]].
 pose proof(runtime_growth_read_invariant _ _ _ _ State First _ _ Input)as RetainedInput.
 pose proof(runtime_growth_read_invariant _ _ _ _ State First _ _ Zero)as RetainedZero.
 pose proof(runtime_growth_name_invariant _ _ _ _ _ _ State First Target)as RetainedTarget.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,RetainedInput,RetainedZero,RetainedTarget,Tail;subst registers.
 destruct(level_cases_zero_compare p fuel names levels(setLocs(AguaL.State memory(locals s))[5%nat][child])value name signal final
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Below After RetainedInput RetainedZero RetainedTarget Read Offset Tail)
 as[Second Result].
 split;[exact(runtime_growth_trans _ _ _ First Second)|exact Result].
Qed.
Theorem level_cases p fuel names levels s budget parameter input zero offset value name returned final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->
 OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->FrontNameMeaning(heap s)parameter name->offset=W 4294967296->
 invoke p(exec p fuel)"lv_cases"[budget;parameter;input;zero;offset]s=Ok(returned,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Lookup Below State Input Zero Target Offset Run.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactLevelCases)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactLevelCases)with levelCasesBody in Body.
 destruct(level_cases_body p fuel names levels(AguaL.State(heap s)(localsInit[budget;parameter;input;zero;offset]))value name signal last
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup(weaken p(Datatypes.S fuel)fuel names levels(Nat.le_succ_diag_r fuel)Below)State Input Zero Target Offset Body)
 as[Growth[values[Signal Result]]].
 subst signal final;cbn[heap retVal]in Growth,Returned|-*;subst returned;split;assumption.
Qed.
End AguaLLevelOpenCases.
Print Assumptions
  AguaLLevelOpenCases.level_cases_at
  AguaLLevelOpenCases.level_cases.
