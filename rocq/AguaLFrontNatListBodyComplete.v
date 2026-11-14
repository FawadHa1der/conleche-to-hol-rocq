(** Every reached natural-list iteration has a valid guarded byte load,
    then completes one of the exact comma, bracket, numeric or error paths. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontMatchSafe
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNatListCode AguaLFrontNatListNumber
 AguaLFrontNatListIteration AguaLFrontNatListNumberComplete.
Import ListNotations X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontMatchSafe
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNatListCode AguaLFrontNatListNumber
 AguaLFrontNatListIteration AguaLFrontNatListNumberComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatListBodyComplete.
Local Opaque word byte U W B UB add eqb.
Theorem nat_list_body_complete p fuel numName digitsName s:
 lookup p numName=Some(exactNumEnd digitsName) ->lookup p digitsName=Some(exactSkip decimalClasses) ->
 U(locals s 0%nat)<U(len8(heap s)243) ->
 exists q t,step p(exec p(Datatypes.S(Datatypes.S fuel)))(natListBody numName)s=Ok(q,t).
Proof.
 intros Number Digits Inside;unfold natListBody;cbn[step evalE bind].
 pose proof(len8_no_larger(heap s)243);pose proof(U_range(locals s 0%nat)).
 destruct(@getZ_exists_bound _ (bytes(heap s)243)(U(locals s 0%nat))ltac:(lia))as[b Read].
 unfold ld8,mapResult,checked;rewrite Read;cbn[bind].
 rewrite nat_list_whitespace;cbn[setLoc locals heap Nat.eqb];set(c:=W(UB b)).
 destruct(eqb c(W 32)||(eqb c(W 9)||eqb c(W 13)));cbn[bind].
 - unfold natListIncrement;cbn[step evalE evalBin bind];eauto.
 - cbn[step evalC evalE evalCmp bind setLoc locals heap Nat.eqb].
   destruct(eqb c(W 93));cbn[bind].
   + unfold natListClose;cbn[step evalC evalE evalCmp bind setLoc locals heap Nat.eqb].
     destruct(negb(eqb(locals s 2%nat)(W 0))),(negb(eqb(locals s 1%nat)(W 0)));
     cbn[andb bind];try rewrite nat_list_fail;
     cbn[step evalArgs evalE evalBin bind setLoc locals Nat.eqb];eauto.
   + destruct(eqb c(W 44));cbn[bind].
     * unfold natListComma;cbn[step evalC evalE evalCmp bind setLoc locals heap Nat.eqb].
       destruct(negb(eqb(locals s 2%nat)(W 0)));cbn[bind].
       -- rewrite nat_list_fail;cbn[bind];eauto.
       -- unfold natListIncrement;cbn[step evalE evalBin bind];eauto.
     * rewrite nat_list_digits;cbn[setLoc locals Nat.eqb].
       destruct((U(W 48)<=?U c)&&(U c<=?U(W 57)));cbn[bind].
       -- apply nat_list_number_complete with(digitsName:=digitsName);assumption.
       -- rewrite nat_list_fail;eauto.
Qed.
End AguaLFrontNatListBodyComplete.
Print Assumptions AguaLFrontNatListBodyComplete.nat_list_body_complete.
