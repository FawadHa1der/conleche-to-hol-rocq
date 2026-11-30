(** Actual normalization followed by structural equality against zero
    decides the exact source zero-equivalence question. This does not yet
    prove the later lv_leq fallback in the enclosing lv_equiv routine. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax LevelCompare X64Words AguaL AguaLArenaNameLevelState AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLLevelCombineCode
 AguaLLevelSimplifyCode AguaLLevelSimplifyContract AguaLLevelSimplify AguaLLevelEqualCode AguaLLevelZeroMeaning AguaLLevelEqualZero.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLLevelCombineCode
 AguaLLevelSimplifyCode AguaLLevelSimplifyContract AguaLLevelSimplify AguaLLevelEqualCode AguaLLevelZeroMeaning AguaLLevelEqualZero.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelZeroDecision.
Theorem simplified_zero_reply value:
 zeroReply(Syntax.Level_simplify value)=W 1<->UniverseCompare.isEquiv value Syntax.LZero=Some true.
Proof. rewrite zero_reply_correct;symmetry;apply UniverseCompare.isEquiv_zero_iff. Qed.
Theorem level_zero_decision p simplifyFuel equalFuel names levels s input zero value simplified after returned final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_eq"=Some exactLevelEqual->
 NameLevelState names levels(heap s)->RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->
 invoke p(exec p simplifyFuel)"lv_simp"[input]s=Ok([simplified],after)->
 invoke p(exec p equalFuel)"lv_eq"[simplified;zero]after=Ok(returned,final)->
 final=after/\returned=[zeroReply(Syntax.Level_simplify value)]/\(returned=[W 1]<->UniverseCompare.isEquiv value Syntax.LZero=Some true).
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup EqualLookup State Input Zero Simplify Equal.
 destruct(level_simplify p NodeLookup AllocLookup CombineLookup SimplifyLookup simplifyFuel names levels s input value[simplified]after State Input Simplify)
 as[Growth[handle[Handle Read]]].
 injection Handle as Same;subst handle.
 pose proof(runtime_growth_shared _ _ _ _ State Growth)as After.
 pose proof(runtime_growth_read _ _ _ _ State Growth _ _ Zero)as ZeroAfter.
 destruct(level_equal_zero p equalFuel levels after simplified zero(Syntax.Level_simplify value)returned final NodeLookup EqualLookup(state_levels _ _ _ After)Read ZeroAfter Equal)
 as[Final Returned].
 split;[exact Final|split;[exact Returned|rewrite Returned;split]].
 - intro Word;injection Word as Word;apply(proj1(simplified_zero_reply value));exact Word.
 - intro Equiv;f_equal;apply(proj2(simplified_zero_reply value));exact Equiv.
Qed.
End AguaLLevelZeroDecision.
Print Assumptions AguaLLevelZeroDecision.level_zero_decision.
