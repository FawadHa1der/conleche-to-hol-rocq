(** The actual case comparison consumes the two real normalized results.
    Its recursive comparison premise is the explicit fuel-induction interface. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameGraph AguaLArenaNameLevelState AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth
 AguaLRuntimeSelectedReturn AguaLLevelLeqZeroContract AguaLLevelCasesCode.
Import ListNotations X64Words AguaL AguaLArenaNameGraph AguaLArenaNameLevelState AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth
 AguaLRuntimeSelectedReturn AguaLLevelLeqZeroContract AguaLLevelCasesCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelCasesAtCompare.
Local Opaque invoke exec.
Theorem level_cases_at_compare p fuel names levels s value signal final:
 LevelLeqZeroContract p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)(locals s 6)value->RuntimeLevelRead levels(heap s)(locals s 7)Syntax.LZero->locals s 4=W 4294967296->
 step p(exec p fuel)levelCasesAtCompare s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros Recursive State Closed Input Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[6%nat]"lv_leq"[Var 0;Var 6;Var 7;Var 4](Return[Var 6])s[locals s 0;locals s 6;locals s 7;locals s 4]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 rewrite Offset in Call.
 destruct(Recursive s(locals s 0)(locals s 6)(locals s 7)value values after State Closed Input Zero Call)
 as[Growth[reply[Values Sound]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail.
 injection Tail as Signal Final;subst signal final;cbn[heap].
 split;[exact Growth|exists[reply];split;[reflexivity|exists reply;auto]].
Qed.
End AguaLLevelCasesAtCompare.
Print Assumptions AguaLLevelCasesAtCompare.level_cases_at_compare.
