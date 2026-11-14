(** All reached byte loads are guarded by the actual array length. The
    quoted digit scanner constructs its actual skip_digits invocation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontMatchSafe
 AguaLFrontSkipCode AguaLFrontSkipComplete AguaLFrontQuotedNatCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontMatchSafe
 AguaLFrontSkipCode AguaLFrontSkipComplete AguaLFrontQuotedNatCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontQuotedNatComplete.
Local Opaque word byte U W B UB eqb add len8 skipValue.
Lemma quoted_nat_guard m index s slot:heap s=m ->locals s slot=index ->
 evalC(quotedNatQuote slot)s=Ok(quoteAt m index).
Proof.
 intros Heap Index;unfold quotedNatQuote,quoteAt;cbn[evalC evalE evalCmp bind];rewrite Heap,Index.
 destruct(U index<?U(len8 m 243))eqn:Inside;cbn[andb bind];[|reflexivity].
 apply Z.ltb_lt in Inside;pose proof(len8_no_larger m 243);pose proof(U_range index).
 destruct(@getZ_exists_bound _ (bytes m 243)(U index)ltac:(lia))as[value Read].
 unfold ld8,mapResult,checked,getD;rewrite Read;reflexivity.
Qed.
Theorem quoted_nat_body_complete p fuel digitsName s:
 lookup p digitsName=Some(exactSkip decimalClasses) ->
 exists t,step p(exec p(Datatypes.S fuel))(quotedNatBody digitsName)s=
 Ok(Returned[quotedNatValue(heap s)(locals s 0%nat)],t) /\ heap t=heap s.
Proof.
 intro Lookup;unfold quotedNatBody,quotedNatValue;cbn[step].
 rewrite(quoted_nat_guard(heap s)(locals s 0%nat)s 0 eq_refl eq_refl).
 destruct(quoteAt(heap s)(locals s 0%nat));cbn[bind];[|eexists;split;reflexivity].
 cbn[step evalArgs evalE evalBin bind].
 rewrite(skip_complete p fuel decimalClasses digitsName s(add(locals s 0%nat)(W 1))Lookup).
 cbn[bind setLocs hd tl];unfold quotedNatTail;cbn[step evalC evalE evalCmp evalBin bind setLoc locals Nat.eqb].
 destruct(eqb(skipValue(heap s)decimalClasses(add(locals s 0%nat)(W 1)))(add(locals s 0%nat)(W 1)));cbn[bind].
 - eexists;split;reflexivity.
 - rewrite(quoted_nat_guard(heap s)(skipValue(heap s)decimalClasses(add(locals s 0%nat)(W 1)))
   (setLoc s 1(skipValue(heap s)decimalClasses(add(locals s 0%nat)(W 1))))1 eq_refl eq_refl).
   destruct(quoteAt(heap s)(skipValue(heap s)decimalClasses(add(locals s 0%nat)(W 1))));
   cbn[bind step evalArgs evalE evalBin setLoc locals Nat.eqb];eexists;split;reflexivity.
Qed.
End AguaLFrontQuotedNatComplete.
Print Assumptions AguaLFrontQuotedNatComplete.quoted_nat_body_complete.
