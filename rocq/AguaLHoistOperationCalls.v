(** The successful dependency-allocation and closure calls in one recognized
    operation arm. This records actual invocations, before semantic transport. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage.
Unset Implicit Arguments.
Module AguaLHoistOperationCalls.
Definition body depsName walkName:=
 Seq(Call[8%nat;9%nat]depsName[Var 6])
 (Call[10%nat]walkName[Var 4;Var 8;Var 9;Const(W 0);Var 0;Var 2;Var 3]).
Inductive Calls p depsName walkName index query order target stack:mem->mem->Prop:=
 |called fuel start vector middle walkStart result final:
  invoke p(exec p fuel)depsName[query]start=Ok(vector,middle)->
  heap walkStart=heap middle->
  invoke p(exec p fuel)walkName[index;hd(W 0)vector;hd(W 0)(tl vector);W 0;order;target;stack]
    walkStart=Ok(result,final)->
  Calls p depsName walkName index query order target stack(heap start)(heap final).
Local Opaque U W invoke exec.
Theorem execution p fuel depsName walkName s signal final:
 step p(exec p fuel)(body depsName walkName)s=Ok(signal,final)->
 signal=Normal/\Calls p depsName walkName(locals s 4)(locals s 6)(locals s 0)(locals s 2)(locals s 3)
   (heap s)(heap final)/\
 (forall slot,slot<>8%nat->slot<>9%nat->slot<>10%nat->locals final slot=locals s slot).
Proof.
 intro Run;cbn[body step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)depsName[locals s 6]s)as[[vector middle]|error]eqn:Deps;
 cbn[bind]in Run;[|discriminate].
 pose proof(@invoke_locals p(exec p fuel)depsName _ s vector middle Deps)as MiddleLocals.
 cbn[setLocs setLoc heap locals hd tl Nat.eqb]in Run;rewrite MiddleLocals in Run.
 match type of Run with
 |context[invoke p(exec p fuel)walkName ?args ?start]=>
  destruct(invoke p(exec p fuel)walkName args start)as[[result last]|error]eqn:Walk;
  cbn[bind]in Run;[|discriminate];
  pose proof(@invoke_locals p(exec p fuel)walkName args start result last Walk)as LastLocals
 end.
 injection Run as Signal Final;subst signal final;split;[reflexivity|split].
 - cbn[setLocs setLoc heap];eapply called with(walkStart:=setLoc(setLoc middle 8(hd(W 0)vector))9(hd(W 0)(tl vector)));[exact Deps|reflexivity|exact Walk].
 - intros slot Eight Nine Ten;cbn[setLocs setLoc locals hd tl];rewrite LastLocals.
   cbn[setLocs setLoc locals hd tl];rewrite MiddleLocals.
   destruct(Nat.eqb slot 10)eqn:A;[apply Nat.eqb_eq in A;contradiction|].
   destruct(Nat.eqb slot 9)eqn:B;[apply Nat.eqb_eq in B;contradiction|].
   destruct(Nat.eqb slot 8)eqn:C;[apply Nat.eqb_eq in C;contradiction|reflexivity].
Qed.
End AguaLHoistOperationCalls.
Print Assumptions AguaLHoistOperationCalls.execution.
