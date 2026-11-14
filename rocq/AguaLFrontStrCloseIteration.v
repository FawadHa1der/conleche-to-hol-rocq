(** Composition of the real scan command and post-scan quote checks. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontEscapeRun
  AguaLFrontStrCloseCode AguaLFrontStrCloseTail.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontEscapeRun AguaLFrontStrCloseCode AguaLFrontStrCloseTail.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStrCloseIteration.
Local Opaque word byte U W len8 scanN strCloseTailBody strCloseTailModel.
Theorem str_close_iteration p k classes s signal final :
  step p k(strCloseIteration classes)s=Ok(signal,final) -> heap final=heap s /\
  match strCloseStepModel(heap s)classes(locals s 0)with
  | CloseDone value=>signal=Returned[value]
  | CloseNext next=>signal=Normal /\ locals final 0=next end.
Proof.
  intro Run;unfold strCloseIteration in Run;cbn[step evalE bind src8]in Run.
  destruct((U(locals s 0)<=?U(len8(heap s)243))&&
    (U(len8(heap s)243)<=?Z.of_nat(List.length(bytes(heap s)243))))eqn:Bounds;cbn[bind]in Run;[|discriminate].
  pose proof(str_close_tail_body p k _ signal final Run)as Tail.
  cbn[setLoc locals heap Nat.eqb]in Tail;exact Tail.
Qed.
Print Assumptions str_close_iteration.
End AguaLFrontStrCloseIteration.
