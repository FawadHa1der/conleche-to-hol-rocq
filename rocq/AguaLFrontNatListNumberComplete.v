(** The numeric transition in scan_nat_list executes through the real
    terminating num_end call, retaining every actual rejection guard. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontNumEndComplete AguaLFrontNatListCode AguaLFrontNatListNumber.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontNumEndComplete AguaLFrontNatListCode AguaLFrontNatListNumber.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatListNumberComplete.
Local Opaque word byte U W B UB add eqb numEndValue.
Theorem nat_list_number_complete p fuel numName digitsName s:
 lookup p numName=Some(exactNumEnd digitsName) ->lookup p digitsName=Some(exactSkip decimalClasses) ->
 exists q t,step p(exec p(Datatypes.S(Datatypes.S fuel)))(natListNumber numName)s=Ok(q,t).
Proof.
 intros Number Digits;unfold natListNumber;cbn[step evalC evalE evalCmp bind].
 destruct(eqb(locals s 2%nat)(W 0));cbn[bind].
 - rewrite nat_list_fail;cbn[bind];eauto.
 - cbn[step evalArgs evalE bind].
   rewrite(num_end_complete p fuel numName digitsName s(locals s 0%nat)Number Digits).
   cbn[step evalC evalE evalCmp bind setLocs setLoc locals Nat.eqb hd tl].
   destruct(eqb(numEndValue(heap s)(locals s 0%nat))(locals s 0%nat));cbn[bind].
   + rewrite nat_list_fail;cbn[bind];eauto.
   + cbn[step evalE evalBin bind setLoc locals Nat.eqb];eauto.
Qed.
End AguaLFrontNatListNumberComplete.
Print Assumptions AguaLFrontNatListNumberComplete.nat_list_number_complete.
