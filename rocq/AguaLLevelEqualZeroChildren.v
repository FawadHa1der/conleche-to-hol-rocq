(** Both actual recursive comparisons of zero-node payloads take the
    same-handle shortcut, even though raw zero need not be a valid handle. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLRuntimeSelectedReturn AguaLLevelEqualCode AguaLLevelEqualSame.
Import ListNotations X64Words AguaL AguaLRuntimeSelectedReturn AguaLLevelEqualCode AguaLLevelEqualSame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelEqualZeroChildren.
Local Opaque invoke exec.
Theorem level_equal_zero_children p fuel s signal final:
 lookup p "lv_eq"=Some exactLevelEqual->locals s 3=W 0->locals s 4=W 0->locals s 6=W 0->locals s 7=W 0->
 step p(exec p fuel)levelEqualChildren s=Ok(signal,final)->heap final=heap s/\signal=Returned[W 1].
Proof.
 intros Lookup LeftFirst LeftSecond RightFirst RightSecond Run.
 destruct(runtime_call_sequence p(exec p fuel)[8%nat]"lv_eq"[Var 3;Var 6]_ s[locals s 3;locals s 6]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 rewrite LeftFirst,RightFirst in Call.
 destruct(level_equal_same p fuel s(W 0)values after Lookup Call)as[After Values];subst after values.
 apply runtime_skip_branch in Tail;[|reflexivity].
 destruct(runtime_call_sequence p(exec p fuel)[8%nat]"lv_eq"[Var 4;Var 7]_
 (setLocs s[8%nat][W 1])[locals s 4;locals s 7]signal final eq_refl Tail)
 as[values[after[Call2 Tail2]]].
 rewrite LeftSecond,RightSecond in Call2.
 destruct(level_equal_same p fuel(setLocs s[8%nat][W 1])(W 0)values after Lookup Call2)as[After Values];subst after values.
 cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail2.
 injection Tail2 as Signal Final;subst signal final;split;reflexivity.
Qed.
End AguaLLevelEqualZeroChildren.
Print Assumptions AguaLLevelEqualZeroChildren.level_equal_zero_children.
