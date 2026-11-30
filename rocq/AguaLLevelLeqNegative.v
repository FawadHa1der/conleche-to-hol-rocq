(** Exact negative-offset comparison against zero. Arbitrary budget words
    either take the real exhausted exit or the real negative/right-zero exit. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaHandleTagTable AguaLArenaLevelStores
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelView AguaLRuntimeSelectedReturn AguaLLevelLeqCode.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaHandleTagTable AguaLArenaLevelStores
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelView AguaLRuntimeSelectedReturn AguaLLevelLeqCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelLeqNegative.
Local Opaque invoke exec.
Theorem level_leq_negative_right p fuel levels s signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->LevelStores levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967295->
 step p(exec p fuel)levelLeqRightNode s=Ok(signal,final)->heap final=heap s/\signal=Returned[W 1].
Proof.
 intros NodeLookup Stores Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[7%nat;8%nat;9%nat]"lv_node"[Var 2]_ s[locals s 2]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 2)Syntax.LZero values after NodeLookup Stores Zero Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values;cbn[sourceLevelTag]in Tail.
 assert(Selected:evalC(CAnd(Compare Eq(Var 7)(Const(W 0)))(Compare Ult(Var 3)(Const(W 4294967296))))(setLocs s[7%nat;8%nat;9%nat][W 0;lhs;rhs])=Ok true).
 { cbn[evalC evalCmp evalE bind setLocs setLoc locals Nat.eqb hd tl];rewrite Offset;reflexivity. }
 destruct(runtime_immediate_return p(exec p fuel)_ [Const(W 1)]levelLeqRest(setLocs s[7%nat;8%nat;9%nat][W 0;lhs;rhs])[W 1]signal final Selected eq_refl Tail)
 as[Signal Final].
 subst final;split;[reflexivity|exact Signal].
Qed.
Theorem level_leq_negative_left p fuel levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->LevelStores levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967295->
 step p(exec p fuel)levelLeqLeftNode s=Ok(signal,final)->heap final=heap s/\signal=Returned[W 1].
Proof.
 intros NodeLookup Stores Input Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[4%nat;5%nat;6%nat]"lv_node"[Var 1]_ s[locals s 1]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 1)value values after NodeLookup Stores Input Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values.
 apply runtime_skip_branch in Tail.
 - exact(level_leq_negative_right p fuel levels(setLocs s[4%nat;5%nat;6%nat][W(sourceLevelTag value);lhs;rhs])signal final NodeLookup Stores Zero Offset Tail).
 - cbn[evalC evalCmp evalE bind setLocs setLoc locals Nat.eqb hd tl];rewrite Offset;destruct value;reflexivity.
Qed.
Theorem level_leq_negative_body p fuel levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->LevelStores levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967295->
 step p(exec p fuel)levelLeqBody s=Ok(signal,final)->heap final=heap s/\(signal=Returned[W 0]\/signal=Returned[W 1]).
Proof.
 intros NodeLookup Stores Input Zero Offset Run;destruct(eqb(locals s 0)(W 0))eqn:Budget.
 - assert(Selected:evalC(Compare Eq(Var 0)(Const(W 0)))s=Ok true)by(cbn[evalC evalCmp evalE bind];rewrite Budget;reflexivity).
   destruct(runtime_immediate_return p(exec p fuel)(Compare Eq(Var 0)(Const(W 0)))[Const(W 0)]levelLeqLeftNode s[W 0]signal final Selected eq_refl Run)
   as[Signal Final];subst final;auto.
 - apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite Budget;reflexivity].
   destruct(level_leq_negative_left p fuel levels s value signal final NodeLookup Stores Input Zero Offset Run)as[Heap Signal];auto.
Qed.
Theorem level_leq_negative p fuel levels s budget input zero value returned final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lv_leq"=Some exactLevelLeq->LevelStores levels(heap s)->RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->
 invoke p(exec p fuel)"lv_leq"[budget;input;zero;W 4294967295]s=Ok(returned,final)->final=s/\(returned=[W 0]\/returned=[W 1]).
Proof.
 intros NodeLookup Lookup Stores Input Zero Run;destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactLevelLeq)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactLevelLeq)with levelLeqBody in Body.
 destruct(level_leq_negative_body p fuel levels(AguaL.State(heap s)(localsInit[budget;input;zero;W 4294967295]))value signal last NodeLookup Stores Input Zero eq_refl Body)
 as[Heap Signal].
 subst final;cbn[heap]in Heap|-*;rewrite Heap;split;[destruct s;reflexivity|].
 destruct Signal as[Signal|Signal];subst signal;cbn[retVal]in Returned;auto.
Qed.
End AguaLLevelLeqNegative.
Print Assumptions AguaLLevelLeqNegative.level_leq_negative.
