(** Actual left-imax comparison and zero-right fallback calls. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn
 AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxRightZero.
Import ListNotations X64Words AguaL AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn
 AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxRightZero.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelIMaxLeftCalls.
Local Opaque invoke exec.
Theorem level_imax_left_compare p fuel names levels s value signal final:
 LevelLeqZeroContract p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)(locals s 10)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelIMaxLeftCompare s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros Recursive State Closed Input Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[10%nat]"lv_leq"[Var 0;Var 10;Var 2;Var 3](Return[Var 10])s[locals s 0;locals s 10;locals s 2;locals s 3]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 rewrite Offset in Call.
 destruct(Recursive s(locals s 0)(locals s 10)(locals s 2)value values after State Closed Input Zero Call)
 as[Growth[reply[Values Sound]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail.
 injection Tail as Signal Final;subst signal final;cbn[heap].
 split;[exact Growth|exists[reply];split;[reflexivity|exists reply;auto]].
Qed.
Theorem level_imax_left_fallback_invariant p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lv_imax_r"=Some exactLevelIMaxRight->NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->
 step p(exec p fuel)levelIMaxLeftFallback s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup Lookup State Zero Run.
 destruct(runtime_call_sequence p(exec p fuel)[10%nat]"lv_imax_r"[Var 0;Var 1;Var 2;Var 3](Return[Var 10])s[locals s 0;locals s 1;locals s 2;locals s 3]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(level_imax_right_zero p fuel levels s(locals s 0)(locals s 1)(locals s 2)(locals s 3)values after NodeLookup Lookup(invariant_levels _ _ _ State)Zero Call)
 as[After Values].
 subst after values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail.
 injection Tail as Signal Final;subst signal final;cbn[heap].
 split;[apply runtime_growth_refl|exists[W 0];split;[reflexivity|exists(W 0);split;[reflexivity|]]].
 intro Impossible;apply(f_equal U)in Impossible;discriminate Impossible.
Qed.

(** The constructed-state interface for existing callers. *)
Theorem level_imax_left_fallback p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lv_imax_r"=Some exactLevelIMaxRight->NameLevelState names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->
 step p(exec p fuel)levelIMaxLeftFallback s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros Node Lookup State.
 exact (level_imax_left_fallback_invariant p fuel names levels s value signal final
   Node Lookup (constructed_state_invariant _ _ _ State)).
Qed.
End AguaLLevelIMaxLeftCalls.
Print Assumptions
  AguaLLevelIMaxLeftCalls.level_imax_left_fallback
  AguaLLevelIMaxLeftCalls.level_imax_left_fallback_invariant.
