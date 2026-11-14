(** The real UTF-8 validator iteration constructs its character call after
    the checked ASCII scan, preserving the exact reached-read conditions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontUtf8CharCode AguaLFrontUtf8CharModel
 AguaLFrontUtf8CharComplete AguaLFrontUtf8ValidCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontUtf8CharCode AguaLFrontUtf8CharModel
 AguaLFrontUtf8CharComplete AguaLFrontUtf8ValidCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8ValidComplete.
Local Opaque word byte U W B UB add sub eqb utf8CharModel scanN.
Theorem utf8_valid_tail_exists p fuel name s:
 lookup p name=Some exactUtf8Char ->
 U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 U(locals s 1%nat)+4<wordModulus ->
 exists q t,step p(exec p(Datatypes.S fuel))(utf8ValidTail name)s=Ok(q,t).
Proof.
 intros Name Bound Room;unfold utf8ValidTail;cbn[step evalC evalE evalCmp bind].
 destruct(U(locals s 0%nat)<?U(locals s 1%nat))eqn:Inside;cbn[step evalArgs evalE bind];[|eauto].
 rewrite(utf8_char_complete p fuel name s(locals s 0%nat)(locals s 1%nat)
  Name ltac:(apply Z.ltb_lt;exact Inside)Bound Room).
 cbn[bind step evalC evalE evalCmp evalArgs evalBin setLocs setLoc locals heap Nat.eqb hd tl].
 destruct(eqb(snd(utf8CharModel(heap s)(locals s 0%nat)(locals s 1%nat)))(W 0));
 cbn[step evalArgs evalE evalBin bind setLocs setLoc locals heap Nat.eqb hd tl];eauto.
Qed.
Theorem utf8_valid_iteration_exists p fuel classes name s:
 lookup p name=Some exactUtf8Char ->
 U(locals s 0%nat)<U(locals s 1%nat) ->
 U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 U(locals s 1%nat)+4<wordModulus ->
 exists q t,step p(exec p(Datatypes.S fuel))(utf8ValidIteration classes name)s=Ok(q,t).
Proof.
 intros Name Inside Bound Room;unfold utf8ValidIteration;cbn[step evalE src8 bind].
 assert(Before:(U(locals s 0%nat)<=?U(locals s 1%nat))=true)by(apply Z.leb_le;lia).
 assert(Within:(U(locals s 1%nat)<=?Z.of_nat(List.length(bytes(heap s)243)))=true)
 by(apply Z.leb_le;exact Bound).
 rewrite Before,Within;cbn[andb bind];apply utf8_valid_tail_exists;
 cbn[setLoc locals heap Nat.eqb];assumption.
Qed.
End AguaLFrontUtf8ValidComplete.
Print Assumptions AguaLFrontUtf8ValidComplete.utf8_valid_iteration_exists.
