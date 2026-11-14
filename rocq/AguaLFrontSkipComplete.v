(** The guarded scan interval used by skip_ws and skip_digits is always
    valid, even when the source array length is reduced to a word. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontMatchSafe AguaLFrontSkipCode AguaLFrontSkipExecution.
Import ListNotations X64Words AguaL AguaLFrontMatchSafe AguaLFrontSkipCode AguaLFrontSkipExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSkipComplete.
Local Opaque word byte U W add sub scanN len8.
Lemma skip_changed_bound m classes index:skipValue m classes index<>index ->
 0<=U index<Z.of_nat(List.length(bytes m 243)).
Proof.
 unfold skipValue;destruct(U index<?U(len8 m 243))eqn:Inside;[|congruence].
 intro Different;apply Z.ltb_lt in Inside;pose proof(len8_no_larger m 243);pose proof(U_range index);lia.
Qed.
Theorem skip_body_complete p k classes s:
 exists q t,step p k(skipBody classes)s=Ok(q,t).
Proof.
 unfold skipBody;cbn[step evalC evalE evalCmp evalArgs bind setLoc locals heap src8 Nat.eqb].
 destruct(U(locals s 0)<?U(len8(heap s)243))eqn:Inside;
 cbn[step evalC evalE evalCmp evalArgs bind setLoc locals heap src8 Nat.eqb];[|eauto].
 apply Z.ltb_lt in Inside.
 assert(Before:(U(locals s 0)<=?U(len8(heap s)243))=true)by(apply Z.leb_le;lia).
 assert(Within:(U(len8(heap s)243)<=?Z.of_nat(List.length(bytes(heap s)243)))=true)
 by(apply Z.leb_le;apply len8_no_larger).
 rewrite Before,Within;cbn[andb bind step evalE evalArgs setLoc locals heap Nat.eqb];eauto.
Qed.
Theorem skip_complete p fuel classes name s index:
 lookup p name=Some(exactSkip classes) ->
 invoke p(exec p(Datatypes.S fuel))name[index]s=Ok([skipValue(heap s)classes index],s).
Proof.
 intro Lookup;destruct(skip_body_complete p(exec p fuel)classes(State(heap s)(localsInit[index])))as[q[t Run]].
 destruct(skip_body p(exec p fuel)classes(State(heap s)(localsInit[index]))q t Run)as[Signal Heap].
 subst q;unfold invoke;rewrite Lookup.
 change(bind(step p(exec p fuel)(skipBody classes)(State(heap s)(localsInit[index])))
  (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=
  Ok([skipValue(heap s)classes index],s)).
 rewrite Run;cbn[bind retVal heap locals localsInit nth];rewrite Heap;destruct s;reflexivity.
Qed.
End AguaLFrontSkipComplete.
Print Assumptions AguaLFrontSkipComplete.skip_complete.
