(** The numeric hints tail executes every guarded read and nested scanner
    call, yielding its exact physical endpoint without a call premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontMatchSafe
 AguaLFrontSkipCode AguaLFrontSkipComplete AguaLFrontNumEndCode AguaLFrontNumEndComplete AguaLFrontHintsNumCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontMatchSafe
 AguaLFrontSkipCode AguaLFrontSkipComplete AguaLFrontNumEndCode AguaLFrontNumEndComplete AguaLFrontHintsNumCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHintsNumComplete.
Local Opaque word byte U W B UB add eqb numEndValue skipValue.
Lemma hints_num_tail_complete p call s:
 step p call hintsNumTail s=Ok(Returned[hintsNumEnd(heap s)(locals s 2%nat)],s).
Proof.
 unfold hintsNumTail,hintsNumEnd;cbn[step evalC evalE evalCmp bind].
 destruct(U(locals s 2%nat)<?U(len8(heap s)243))eqn:Inside;cbn[andb bind].
 - apply Z.ltb_lt in Inside;pose proof(len8_no_larger(heap s)243);pose proof(U_range(locals s 2%nat)).
   destruct(@getZ_exists_bound _ (bytes(heap s)243)(U(locals s 2%nat))ltac:(lia))as[b Read].
   unfold ld8,getD;rewrite Read;cbn[checked mapResult bind].
   destruct(eqb(W(UB b))(W 125));cbn[step evalArgs evalE evalBin hintsNumFail bind];reflexivity.
 - cbn[step evalArgs evalE hintsNumFail bind];reflexivity.
Qed.
Theorem hints_num_body_complete p fuel numName digitsName skipName s:
 lookup p numName=Some(exactNumEnd digitsName) ->lookup p digitsName=Some(exactSkip decimalClasses) ->
 lookup p skipName=Some(exactSkip whitespaceClasses) ->
 step p(exec p(Datatypes.S(Datatypes.S fuel)))(hintsNumBody numName skipName)s=
 Ok(Returned[hintsNumValue(heap s)(locals s 0%nat)],hintsNumState s).
Proof.
 intros Num Digits Skip;unfold hintsNumBody;cbn[step evalArgs evalE bind].
 rewrite(num_end_complete p fuel numName digitsName s(locals s 0%nat)Num Digits).
 cbn[step evalC evalE evalCmp bind setLocs setLoc locals heap Nat.eqb hd tl].
 unfold hintsNumValue,hintsNumState;destruct(eqb(numEndValue(heap s)(locals s 0%nat))(locals s 0%nat));
 cbn[step evalArgs evalE hintsNumFail bind setLoc locals heap Nat.eqb];[reflexivity|].
 rewrite(skip_complete p(Datatypes.S fuel)whitespaceClasses skipName
 (setLoc s 1(numEndValue(heap s)(locals s 0%nat)))(numEndValue(heap s)(locals s 0%nat))Skip).
 cbn[bind setLocs hd tl];rewrite hints_num_tail_complete;reflexivity.
Qed.
Theorem hints_num_complete p fuel name numName digitsName skipName s index:
 lookup p name=Some(exactHintsNum numName skipName) ->lookup p numName=Some(exactNumEnd digitsName) ->
 lookup p digitsName=Some(exactSkip decimalClasses) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 invoke p(exec p(Datatypes.S(Datatypes.S(Datatypes.S fuel))))name[index]s=Ok([hintsNumValue(heap s)index],s).
Proof.
 intros Name Num Digits Skip;unfold invoke;rewrite Name.
 change(bind(step p(exec p(Datatypes.S(Datatypes.S fuel)))(hintsNumBody numName skipName)(State(heap s)(localsInit[index])))
 (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=Ok([hintsNumValue(heap s)index],s)).
 rewrite(hints_num_body_complete p fuel numName digitsName skipName _ Num Digits Skip).
 cbn[bind retVal];unfold hintsNumState;cbn[heap locals localsInit nth];destruct(eqb(numEndValue(heap s)index)index);
 cbn[heap setLoc];destruct s;reflexivity.
Qed.
End AguaLFrontHintsNumComplete.
Print Assumptions AguaLFrontHintsNumComplete.hints_num_complete.
