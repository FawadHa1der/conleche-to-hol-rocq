(** The actual conditional in hoist_deps realizes the ground action and
    preserves every caller local except its discarded result slot 8. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLHoistGroundDecision AguaLHoistGroundAction.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLHoistGroundDecision AguaLHoistGroundAction.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistGroundBranch.
Definition branch closureName:=
 Ite(CAnd(Compare Ne(Var 7)(Const(W 0)))(Compare Ult(Binary BAdd(Var 0)(Const(W 1)))(Var 7)))
 (Call[8%nat]closureName[Var 0;Binary BSub(Var 7)(Const(W 1));Var 4;Var 5;Var 6])Skip.
Local Opaque U W add sub eqb.
Theorem execution p fuel closureName s r final:
 step p(exec p fuel)(branch closureName)s=Ok(r,final)->r=Normal/\
 Action p closureName(locals s 0)(locals s 4)(locals s 5)(locals s 6)(locals s 7)(heap s)(heap final)/\
 (forall slot,slot<>8%nat->locals final slot=locals s slot).
Proof.
 intro Run;unfold branch in Run;cbn[step evalC evalE evalCmp evalBin bind]in Run.
 destruct(eqb(locals s 7)(W 0))eqn:Empty;cbn[negb step bind]in Run.
 - injection Run as Signal Final;subst r final;split;[reflexivity|split].
   + apply AguaLHoistGroundAction.skip;unfold groundGuard;rewrite Empty;reflexivity.
   + intros slot Other;reflexivity.
 - destruct(U(add(locals s 0)(W 1))<?U(locals s 7))eqn:Later;cbn[step evalE evalArgs evalBin bind]in Run.
   + destruct(invoke p(exec p fuel)closureName[locals s 0;sub(locals s 7)(W 1);locals s 4;locals s 5;locals s 6]s)
    as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate].
     injection Run as Signal Final;subst r final;split;[reflexivity|split].
     * cbn[setLocs setLoc heap];apply AguaLHoistGroundAction.take with(fuel:=fuel)(start:=s)(values:=values).
       -- unfold groundGuard;rewrite Empty,Later;reflexivity.
       -- exact Call.
     * pose proof(@invoke_locals p(exec p fuel)closureName _ s values after Call)as Locals.
       intros slot Other;cbn[setLocs setLoc locals hd tl];rewrite Locals.
       destruct(Nat.eqb slot 8)eqn:Same;[apply Nat.eqb_eq in Same;contradiction|reflexivity].
   + injection Run as Signal Final;subst r final;split;[reflexivity|split].
     * apply AguaLHoistGroundAction.skip;unfold groundGuard;rewrite Empty,Later;reflexivity.
     * intros slot Other;reflexivity.
Qed.
End AguaLHoistGroundBranch.
Print Assumptions AguaLHoistGroundBranch.execution.
