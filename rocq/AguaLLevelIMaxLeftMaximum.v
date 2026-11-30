(** Actual imax-over-max distribution, normalization and recursive zero
    comparison retain the source soundness fact through actual allocations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelDistributionCode AguaLLevelDistribution AguaLLevelZeroSemantics AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeftCalls.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelDistributionCode AguaLLevelDistribution AguaLLevelZeroSemantics AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeftCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelIMaxLeftMaximum.
Local Opaque invoke exec.
Theorem level_imax_left_maximum p fuel names levels s a x y signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_dist2"=Some exactLevelDist2->LevelLeqZeroContract p fuel names levels->
 NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)(locals s 5)a->RuntimeLevelRead levels(heap s)(locals s 8)x->RuntimeLevelRead levels(heap s)(locals s 9)y->
 RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelIMaxLeftMaximum s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned(Syntax.LIMax a(Syntax.LMax x y)).
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup Lookup Recursive State Closed A X Y Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[10%nat]"lv_dist2"[Var 5;Var 8;Var 9]_ s[locals s 5;locals s 8;locals s 9]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 destruct(level_dist2 p fuel names levels s(locals s 5)(locals s 8)(locals s 9)a x y values after NodeLookup AllocLookup CombineLookup SimplifyLookup Lookup State A X Y Call)
 as[First[child[Values Read]]].
 pose proof(runtime_growth_shared _ _ _ _ State First)as After.
 pose proof(runtime_growth_read _ _ _ _ State First _ _ Zero)as RetainedZero.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,RetainedZero,Tail;subst registers.
 destruct(level_imax_left_compare p fuel names levels(setLocs(AguaL.State memory(locals s))[10%nat][child])(Syntax.Level_simplify(Syntax.LMax(Syntax.LIMax a x)(Syntax.LIMax a y)))signal final Recursive After Closed Read RetainedZero Offset Tail)
 as[Second[returned[Signal[reply[Values Sound]]]]].
 split;[exact(runtime_growth_trans _ _ _ First Second)|exists returned;split;[exact Signal|exists reply;split;[exact Values|]]].
 intro Accepted;apply level_zero_distribution;exact(Sound Accepted).
Qed.
End AguaLLevelIMaxLeftMaximum.
Print Assumptions AguaLLevelIMaxLeftMaximum.level_imax_left_maximum.
