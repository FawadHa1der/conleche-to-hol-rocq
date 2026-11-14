(** Compose the real ASCII Scan8 command with the ordinary character call
    while preserving the input memory and the validator end cursor. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontEscapeRun
  AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidTail.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontEscapeRun
  AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidTail.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8ValidIteration.
Local Opaque word byte U W scanN utf8ValidTail utf8ValidTailModel.
Theorem utf8_valid_iteration p fuel classes name s signal final : Utf8CharContract p name ->
  step p(exec p fuel)(utf8ValidIteration classes name)s=Ok(signal,final) ->
  heap final=heap s /\ locals final 1=locals s 1 /\
  match utf8ValidStepModel(heap s)classes(locals s 0)(locals s 1)with
  |ValidDone value=>signal=Returned[value]
  |ValidNext next=>signal=Normal /\ locals final 0=next end.
Proof.
  intros Char Run;unfold utf8ValidIteration in Run;cbn[step evalE bind src8]in Run.
  destruct((U(locals s 0)<=?U(locals s 1))&&
    (U(locals s 1)<=?Z.of_nat(List.length(bytes(heap s)243))))eqn:Bounds;cbn[bind]in Run;[|discriminate].
  pose proof(utf8_valid_tail p fuel name _ signal final Char Run)as Tail.
  cbn[setLoc locals heap Nat.eqb]in Tail;exact Tail.
Qed.
Print Assumptions utf8_valid_iteration.
End AguaLFrontUtf8ValidIteration.
