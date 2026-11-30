(** Actual nested-imax distribution and recursive zero comparison compose
    through their real returned handles and preserved right zero node. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn
 AguaLLevelDistributionCode AguaLLevelDistributionNested AguaLLevelZeroSemantics AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeftCalls.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn
 AguaLLevelDistributionCode AguaLLevelDistributionNested AguaLLevelZeroSemantics AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeftCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelIMaxLeftNested.
Local Opaque invoke exec.
Theorem level_imax_left_nested p fuel names levels s a x y signal final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_dist1"=Some exactLevelDist1->LevelLeqZeroContract p fuel names levels->
 NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)(locals s 5)a->RuntimeLevelRead levels(heap s)(locals s 9)y->RuntimeLevelRead levels(heap s)(locals s 6)(Syntax.LIMax x y)->
 RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelIMaxLeftNested s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned(Syntax.LIMax a(Syntax.LIMax x y)).
Proof.
 intros AllocLookup Lookup Recursive State Closed A Y XY Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[10%nat]"lv_dist1"[Var 5;Var 9;Var 6]_ s[locals s 5;locals s 9;locals s 6]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 destruct(level_dist1 p fuel names levels s(locals s 5)(locals s 9)(locals s 6)a y(Syntax.LIMax x y)values after AllocLookup Lookup State A Y XY Call)
 as[First[child[Values Read]]].
 pose proof(runtime_growth_shared _ _ _ _ State First)as After.
 pose proof(runtime_growth_read _ _ _ _ State First _ _ Zero)as RetainedZero.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,RetainedZero,Tail;subst registers.
 destruct(level_imax_left_compare p fuel names levels(setLocs(AguaL.State memory(locals s))[10%nat][child])(Syntax.LMax(Syntax.LIMax a y)(Syntax.LIMax x y))signal final Recursive After Closed Read RetainedZero Offset Tail)
 as[Second[returned[Signal[reply[Values Sound]]]]].
 split;[exact(runtime_growth_trans _ _ _ First Second)|exists returned;split;[exact Signal|exists reply;split;[exact Values|]]].
 intro Accepted;apply level_zero_nested;exact(Sound Accepted).
Qed.
End AguaLLevelIMaxLeftNested.
Print Assumptions AguaLLevelIMaxLeftNested.level_imax_left_nested.
