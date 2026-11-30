(** Original left-max comparison checks both actual child replies. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn AguaLLevelZeroSemantics AguaLLevelLeqZeroContract AguaLLevelLeqCode.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn AguaLLevelZeroSemantics AguaLLevelLeqZeroContract AguaLLevelLeqCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelRestMaximum.
Local Opaque invoke exec.
Theorem level_rest_max_second p fuel names levels s value signal final:
 LevelLeqZeroContract p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)(locals s 6)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelRestLeftMaxSecond s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros Recursive State Closed Input Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[10%nat]"lv_leq"[Var 0;Var 6;Var 2;Var 3](Return[Var 10])s[locals s 0;locals s 6;locals s 2;locals s 3]signal final eq_refl Run)
 as[values[after[Call Tail]]];rewrite Offset in Call.
 destruct(Recursive s(locals s 0)(locals s 6)(locals s 2)value values after State Closed Input Zero Call)as[Growth[reply[Values Sound]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail.
 injection Tail as Signal Final;subst signal final;cbn[heap].
 split;[exact Growth|exists[reply];split;[reflexivity|exists reply;auto]].
Qed.
Theorem level_rest_maximum p fuel names levels s a b signal final:
 LevelLeqZeroContract p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)(locals s 5)a->RuntimeLevelRead levels(heap s)(locals s 6)b->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelRestLeftMaxBranch s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned(Syntax.LMax a b).
Proof.
 intros Recursive State Closed A B Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[10%nat]"lv_leq"[Var 0;Var 5;Var 2;Var 3]_ s[locals s 0;locals s 5;locals s 2;locals s 3]signal final eq_refl Run)
 as[values[after[Call Tail]]];rewrite Offset in Call.
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 destruct(Recursive s(locals s 0)(locals s 5)(locals s 2)a values after State Closed A Zero Call)as[First[reply[Values Sound]]].
 pose proof(runtime_growth_shared _ _ _ _ State First)as After.
 pose proof(runtime_growth_read _ _ _ _ State First _ _ B)as RetainedB.
 pose proof(runtime_growth_read _ _ _ _ State First _ _ Zero)as RetainedZero.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,RetainedB,RetainedZero,Tail;subst registers.
 destruct(eqb reply(W 2))eqn:Reply.
 - apply eqb_spec in Reply;subst reply;apply runtime_skip_branch in Tail;[|reflexivity].
   destruct(level_rest_max_second p fuel names levels(setLocs(AguaL.State memory(locals s))[10%nat][W 2])b signal final Recursive After Closed RetainedB RetainedZero Offset Tail)
   as[Second[returned[Signal[result[Returned AcceptedSound]]]]].
   split;[exact(runtime_growth_trans _ _ _ First Second)|exists returned;split;[exact Signal|exists result;split;[exact Returned|]]].
   intros Accepted phi;cbn[Syntax.Level_eval];rewrite(Sound eq_refl phi),(AcceptedSound Accepted phi);reflexivity.
 - assert(Selected:evalC(Compare Ne(Var 10)(Const(W 2)))(setLocs(AguaL.State memory(locals s))[10%nat][reply])=Ok true).
   { cbn[evalC evalCmp evalE bind setLocs setLoc locals Nat.eqb hd tl];rewrite Reply;reflexivity. }
   destruct(runtime_immediate_return p(exec p fuel)(Compare Ne(Var 10)(Const(W 2)))[Var 10]levelRestLeftMaxSecond(setLocs(AguaL.State memory(locals s))[10%nat][reply])[reply]signal final Selected eq_refl Tail)
   as[Signal Final].
   subst final;cbn[heap];split;[exact First|exists[reply];split;[exact Signal|exists reply;split;[reflexivity|]]].
   intro Accepted;apply eqb_false in Reply;contradiction.
Qed.
End AguaLLevelRestMaximum.
Print Assumptions AguaLLevelRestMaximum.level_rest_maximum.
