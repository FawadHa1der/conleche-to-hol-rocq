(** Actual successor comparison reaches the checked negative-offset exit;
    no bound on the caller's budget is assumed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaL AguaLArenaNameLevelState AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn AguaLLevelLeqZeroContract AguaLLevelLeqCode AguaLLevelLeqNegative.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaNameLevelState AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn AguaLLevelLeqZeroContract AguaLLevelLeqCode AguaLLevelLeqNegative.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelRestSuccessor.
Local Opaque invoke exec.
Theorem level_rest_successor_invariant p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lv_leq"=Some exactLevelLeq->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 5)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelRestLeftSuccBranch s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned(Syntax.LSucc value).
Proof.
 intros NodeLookup Lookup State Input Zero Offset Run.
 assert(Args:evalArgs[Var 0;Var 5;Var 2;Binary BSub(Var 3)(Const(W 1))]s=Ok[locals s 0;locals s 5;locals s 2;W 4294967295]).
 { cbn[evalArgs evalE bind];rewrite Offset;reflexivity. }
 destruct(runtime_call_sequence p(exec p fuel)[10%nat]"lv_leq"[Var 0;Var 5;Var 2;Binary BSub(Var 3)(Const(W 1))](Return[Var 10])s[locals s 0;locals s 5;locals s 2;W 4294967295]signal final Args Run)
 as[values[after[Call Tail]]].
 destruct(level_leq_negative p fuel levels s(locals s 0)(locals s 5)(locals s 2)value values after NodeLookup Lookup(invariant_levels _ _ _ State)Input Zero Call)
 as[After[Values|Values]];subst after values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail;
 injection Tail as Signal Final;subst signal final;cbn[heap].
 - split;[apply runtime_growth_refl|exists[W 0];split;[reflexivity|exists(W 0);split;[reflexivity|]]].
   intro Impossible;apply(f_equal U)in Impossible;discriminate Impossible.
 - split;[apply runtime_growth_refl|exists[W 1];split;[reflexivity|exists(W 1);split;[reflexivity|]]].
   intro Impossible;apply(f_equal U)in Impossible;discriminate Impossible.
Qed.

(** The constructed-state interface for existing callers. *)
Theorem level_rest_successor p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lv_leq"=Some exactLevelLeq->NameLevelState names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 5)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelRestLeftSuccBranch s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned(Syntax.LSucc value).
Proof.
 intros Node Lookup State.
 exact (level_rest_successor_invariant p fuel names levels s value signal final
   Node Lookup (constructed_state_invariant _ _ _ State)).
Qed.
End AguaLLevelRestSuccessor.
Print Assumptions
  AguaLLevelRestSuccessor.level_rest_successor
  AguaLLevelRestSuccessor.level_rest_successor_invariant.
