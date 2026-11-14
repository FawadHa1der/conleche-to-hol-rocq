(** All branches of an actual natural-list loop iteration, including
    whitespace, trailing commas, zero elements and the numeric helper call. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontSkipCode
 AguaLFrontNumEndCode AguaLFrontNatListCode AguaLFrontNatListNumber.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontSkipCode
 AguaLFrontNumEndCode AguaLFrontNatListCode AguaLFrontNatListNumber.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatListIteration.
Local Opaque word byte U W B UB add eqb.
Lemma nat_list_whitespace s:evalC natListWhitespace s=
 Ok(eqb(locals s 3%nat)(W 32)||(eqb(locals s 3%nat)(W 9)||eqb(locals s 3%nat)(W 13))).
Proof.
 unfold natListWhitespace;cbn[evalC evalE evalCmp bind];
 destruct(eqb(locals s 3%nat)(W 32)),(eqb(locals s 3%nat)(W 9)),(eqb(locals s 3%nat)(W 13));reflexivity.
Qed.
Lemma nat_list_digits s:evalC natListDigits s=
 Ok((U(W 48)<=?U(locals s 3%nat))&&(U(locals s 3%nat)<=?U(W 57))).
Proof.
 unfold natListDigits;cbn[evalC evalE evalCmp bind];
 destruct(U(W 48)<=?U(locals s 3%nat)),(U(locals s 3%nat)<=?U(W 57));reflexivity.
Qed.
Theorem nat_list_body p fuel numName digitsName s q t:
 lookup p numName=Some(exactNumEnd digitsName) ->lookup p digitsName=Some(exactSkip decimalClasses) ->
 (U(locals s 0%nat)<?U(len8(heap s)243))=true ->
 step p(exec p fuel)(natListBody numName)s=Ok(q,t) ->
 natListPost(heap s)(natListNext(heap s)(locals s 0%nat)(locals s 1%nat)(locals s 2%nat))q t.
Proof.
 intros Number Digits Inside Run;unfold natListBody in Run;cbn[step evalE bind]in Run.
 destruct(ld8(heap s)243(locals s 0%nat))as[c|err]eqn:Read;cbn[bind]in Run;[|discriminate].
 rewrite nat_list_whitespace in Run;cbn[setLoc locals heap Nat.eqb]in Run.
 unfold natListNext;rewrite Inside.
 assert(Byte:c=W(UB(getD(B 0)(bytes(heap s)243)(U(locals s 0%nat))))).
 { unfold ld8,mapResult,checked in Read;destruct(getZ(bytes(heap s)243)(U(locals s 0%nat)))eqn:Get;
   cbn[bind]in Read;try discriminate;unfold getD;rewrite Get;inversion Read;reflexivity. }
 rewrite <-Byte;destruct(eqb c(W 32)||(eqb c(W 9)||eqb c(W 13)));cbn[bind]in Run.
 - unfold natListIncrement in Run;cbn[step evalE evalBin bind setLoc locals heap Nat.eqb]in Run;
   inversion Run;subst;repeat split;reflexivity.
 - cbn[step evalC evalE evalCmp bind setLoc locals heap Nat.eqb]in Run.
   destruct(eqb c(W 93));cbn[bind]in Run.
   + unfold natListClose in Run;cbn[step evalC evalE evalCmp bind setLoc locals heap Nat.eqb]in Run.
     destruct(negb(eqb(locals s 2%nat)(W 0))), (negb(eqb(locals s 1%nat)(W 0)));
     cbn[andb bind]in Run;try rewrite nat_list_fail in Run;
     cbn[step evalArgs evalE evalBin bind setLoc locals Nat.eqb]in Run;
     inversion Run;subst;split;reflexivity.
   + destruct(eqb c(W 44));cbn[bind]in Run.
     * unfold natListComma in Run;cbn[step evalC evalE evalCmp bind setLoc locals heap Nat.eqb]in Run.
       destruct(negb(eqb(locals s 2%nat)(W 0)));cbn[bind]in Run.
       -- rewrite nat_list_fail in Run;cbn[bind]in Run;inversion Run;subst;split;reflexivity.
       -- unfold natListIncrement in Run;cbn[step evalE evalBin bind setLoc locals heap Nat.eqb]in Run;
          inversion Run;subst;repeat split;reflexivity.
     * rewrite nat_list_digits in Run;cbn[setLoc locals Nat.eqb]in Run.
       destruct((U(W 48)<=?U c)&&(U c<=?U(W 57)));cbn[bind]in Run.
       -- pose proof(nat_list_number p fuel numName digitsName _ q t Number Digits Run)as Result.
          cbn[setLoc locals heap Nat.eqb]in Result;exact Result.
       -- rewrite nat_list_fail in Run;inversion Run;subst;split;reflexivity.
Qed.
End AguaLFrontNatListIteration.
Print Assumptions AguaLFrontNatListIteration.nat_list_body.
