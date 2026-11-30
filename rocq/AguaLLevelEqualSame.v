(** The original lv_eq same-handle shortcut returns true without touching
    the heap; this also handles its literal zero-word recursive calls. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLRuntimeSelectedReturn AguaLLevelEqualCode.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLRuntimeSelectedReturn AguaLLevelEqualCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelEqualSame.
Local Opaque invoke exec.
Theorem level_equal_same_body p k s signal final:
 locals s 0=locals s 1->step p k levelEqualBody s=Ok(signal,final)->signal=Returned[W 1]/\final=s.
Proof.
 intros Same Run;eapply(runtime_immediate_return p k(Compare Eq(Var 0)(Var 1))[Const(W 1)]levelEqualNodes s[W 1]signal final);[|reflexivity|exact Run].
 cbn[evalC evalCmp evalE bind];rewrite Same,X64Words.eqb_refl;reflexivity.
Qed.
Theorem level_equal_same p fuel s handle returned final:
 lookup p "lv_eq"=Some exactLevelEqual->invoke p(exec p fuel)"lv_eq"[handle;handle]s=Ok(returned,final)->final=s/\returned=[W 1].
Proof.
 intros Lookup Run;destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactLevelEqual)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactLevelEqual)with levelEqualBody in Body.
 destruct(level_equal_same_body p(exec p fuel)(State(heap s)(localsInit[handle;handle]))signal last eq_refl Body)as[Signal Last].
 subst signal last final;cbn[retVal heap]in Returned|-*;split;[destruct s;reflexivity|exact Returned].
Qed.
End AguaLLevelEqualSame.
Print Assumptions AguaLLevelEqualSame.level_equal_same.
