(** Actual successful post-scan string termination checks implement the
    exact modular close/advance result and preserve the physical memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontStrCloseCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontStrCloseCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStrCloseTail.
Local Opaque word byte U W B UB add sub len8.
Theorem str_close_tail_body p k s signal final :
  step p k strCloseTailBody s=Ok(signal,final) -> heap final=heap s /\
  match strCloseTailModel(heap s)(locals s 0)with
  | CloseDone value=>signal=Returned[value]
  | CloseNext next=>signal=Normal /\ locals final 0=next end.
Proof.
  intro Run;unfold strCloseTailBody in Run;unfold strCloseTailModel,strCloseByte.
  repeat first[progress cbn[step evalC evalE evalCmp evalBin evalArgs bind setLoc locals heap Nat.eqb ld8 mapResult checked]in Run
    |progress unfold ld8,mapResult,checked in Run
    |match type of Run with context[if ?test then _ else _]=>destruct test eqn:? end
    |match type of Run with context[getZ ?xs ?i]=>destruct(getZ xs i)eqn:? end
    |discriminate].
  all:unfold getD;repeat match goal with H:getZ _ _=Some _|-_=>progress rewrite H end.
  all:repeat match goal with H:?test=true|-_=>progress rewrite H|H:?test=false|-_=>progress rewrite H end.
  all:injection Run as Signal State;subst signal final;repeat split;reflexivity.
Qed.
Print Assumptions str_close_tail_body.
End AguaLFrontStrCloseTail.
