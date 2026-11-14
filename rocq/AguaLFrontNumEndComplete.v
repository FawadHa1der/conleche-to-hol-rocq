(** num_end only reads the first byte after skip_digits has advanced.
    That observed advancement proves the checked input read is in bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLByteCommand
 AguaLFrontSkipCode AguaLFrontSkipComplete AguaLFrontNumEndCode AguaLFrontNumEndExecution.
Import ListNotations X64Words X64CompilerBin AguaL AguaLByteCommand
 AguaLFrontSkipCode AguaLFrontSkipComplete AguaLFrontNumEndCode AguaLFrontNumEndExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNumEndComplete.
Local Opaque word byte U W B UB add skipValue.
Theorem num_end_body_complete p fuel digitsName s:
 lookup p digitsName=Some(exactSkip decimalClasses) ->
 exists q t,step p(exec p(Datatypes.S fuel))(numEndBody digitsName)s=Ok(q,t).
Proof.
 intro Digits;cbn[numEndBody step evalArgs evalE bind].
 rewrite(skip_complete p fuel decimalClasses digitsName s(locals s 0)Digits).
 cbn[setLocs setLoc locals Nat.eqb hd tl step evalC evalE evalCmp evalArgs bind].
 destruct(eqb(skipValue(heap s)decimalClasses(locals s 0))(locals s 0))eqn:Empty;
 cbn[step evalArgs evalE setLoc locals Nat.eqb bind];[eauto|].
 apply X64Words.eqb_false in Empty.
 destruct(@getZ_exists_bound _ (bytes(heap s)243)(U(locals s 0))
  (skip_changed_bound(heap s)decimalClasses(locals s 0)Empty))as[b Read].
 unfold ld8;cbn[heap setLoc];rewrite Read;cbn[bind checked mapResult].
 repeat match goal with|-context[if ?test then _ else _]=>destruct test;
  cbn[step evalC evalE evalCmp evalBin evalArgs bind setLoc locals Nat.eqb]end;eauto.
Qed.
Theorem num_end_complete p fuel name digitsName s index:
 lookup p name=Some(exactNumEnd digitsName) ->lookup p digitsName=Some(exactSkip decimalClasses) ->
 invoke p(exec p(Datatypes.S(Datatypes.S fuel)))name[index]s=Ok([numEndValue(heap s)index],s).
Proof.
 intros Lookup Digits.
 destruct(num_end_body_complete p fuel digitsName(State(heap s)(localsInit[index]))Digits)as[q[t Run]].
 destruct(num_end_body p(Datatypes.S fuel)digitsName(State(heap s)(localsInit[index]))q t Digits Run)as[Signal Heap].
 subst q;unfold invoke;rewrite Lookup.
 change(bind(step p(exec p(Datatypes.S fuel))(numEndBody digitsName)(State(heap s)(localsInit[index])))
  (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=
  Ok([numEndValue(heap s)index],s)).
 rewrite Run;cbn[bind retVal heap locals localsInit nth];rewrite Heap;destruct s;reflexivity.
Qed.
End AguaLFrontNumEndComplete.
Print Assumptions AguaLFrontNumEndComplete.num_end_complete.
