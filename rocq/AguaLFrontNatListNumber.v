(** The natural-list numeric transition calls the real num_end. Its finite
    model retains the actual equality guard without adding a progress guard. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontNumEndExecution AguaLFrontNatListCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontNumEndExecution AguaLFrontNatListCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatListNumber.
Definition natListPost m next q t:=heap t=m /\ match next with
 |NatListDone values=>q=Returned values
 |NatListMore index count want=>q=Normal /\ locals t 0%nat=index /\ locals t 1%nat=count /\ locals t 2%nat=want end.
Local Opaque word byte U W B UB add eqb numEndValue.
Lemma nat_list_fail p call s:step p call natListFail s=Ok(Returned natListError,s).
Proof. reflexivity. Qed.
Theorem nat_list_number p fuel numName digitsName s q t :
 lookup p numName=Some(exactNumEnd digitsName) ->lookup p digitsName=Some(exactSkip decimalClasses) ->
 step p(exec p fuel)(natListNumber numName)s=Ok(q,t) ->
 natListPost(heap s)(natListNumberNext(heap s)(locals s 0%nat)(locals s 1%nat)(locals s 2%nat))q t.
Proof.
 intros Number Digits Run;unfold natListNumber in Run;unfold natListNumberNext;
 cbn[step evalC evalE evalCmp bind]in Run.
 destruct(eqb(locals s 2%nat)(W 0));cbn[bind]in Run.
 - rewrite nat_list_fail in Run;cbn[bind]in Run;inversion Run;subst;split;reflexivity.
 - cbn[step evalArgs evalE bind]in Run.
   destruct(invoke p(exec p fuel)numName[locals s 0%nat]s)as[[values after]|error]eqn:Call;
   cbn[bind]in Run;[|discriminate].
   destruct(num_end_invoke p fuel numName digitsName s(locals s 0%nat)values after Number Digits Call)as[Values Same].
   subst values after;cbn[step evalC evalE evalCmp bind setLocs setLoc locals Nat.eqb hd tl]in Run.
   destruct(eqb(numEndValue(heap s)(locals s 0%nat))(locals s 0%nat));cbn[bind]in Run.
   + rewrite nat_list_fail in Run;cbn[bind]in Run;inversion Run;subst;split;reflexivity.
   + cbn[step evalE evalBin bind setLoc locals Nat.eqb]in Run;
     inversion Run;subst;repeat split;reflexivity.
Qed.
End AguaLFrontNatListNumber.
Print Assumptions AguaLFrontNatListNumber.nat_list_number.
