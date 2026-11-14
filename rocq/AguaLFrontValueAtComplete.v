(** Both whitespace calls and the guarded colon byte read in value_at
    execute for every word pair, preserving the actual key sentinel. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontMatchSafe
 AguaLFrontSkipCode AguaLFrontSkipComplete AguaLFrontValueAtCode AguaLFrontValueAtExecution.
Import ListNotations X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontMatchSafe
 AguaLFrontSkipCode AguaLFrontSkipComplete AguaLFrontValueAtCode AguaLFrontValueAtExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontValueAtComplete.
Local Opaque word byte U W B UB eqb add skipValue len8.
Theorem value_at_body_complete p fuel skipName s:
 lookup p skipName=Some(exactSkip whitespaceClasses) ->
 exists q t,step p(exec p(Datatypes.S fuel))(valueAtBody skipName)s=Ok(q,t).
Proof.
 intro Skip;unfold valueAtBody;cbn[step evalArgs evalE evalBin bind].
 rewrite(skip_complete p fuel whitespaceClasses skipName s(add(locals s 1)(W 1))Skip).
 cbn[step evalC evalE evalCmp bind setLocs setLoc locals heap Nat.eqb hd tl].
 set(q:=skipValue(heap s)whitespaceClasses(add(locals s 1)(W 1))).
 destruct(U q<?U(len8(heap s)243))eqn:Inside;cbn[bind].
 - apply Z.ltb_lt in Inside;pose proof(len8_no_larger(heap s)243);pose proof(U_range q).
   destruct(@getZ_exists_bound _ (bytes(heap s)243)(U q)ltac:(lia))as[b Read].
   unfold ld8;cbn[heap setLoc];rewrite Read;cbn[bind checked mapResult].
   destruct(eqb(W(UB b))(W 58));cbn[step evalArgs evalE evalBin bind setLoc locals Nat.eqb].
   + rewrite(skip_complete p fuel whitespaceClasses skipName(setLoc s 2 q)(add q(W 1))Skip).
     cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl];eauto.
   + cbn[step evalArgs evalE bind setLoc locals Nat.eqb];eauto.
 - cbn[step evalArgs evalE bind setLoc locals Nat.eqb];eauto.
Qed.
Theorem value_at_complete p fuel name skipName s index ending:
 lookup p name=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 invoke p(exec p(Datatypes.S(Datatypes.S fuel)))name[index;ending]s=
 Ok([valueAtValue(heap s)index ending],s).
Proof.
 intros Lookup Skip.
 destruct(value_at_body_complete p fuel skipName(State(heap s)(localsInit[index;ending]))Skip)as[q[t Run]].
 destruct(value_at_body p(Datatypes.S fuel)skipName(State(heap s)(localsInit[index;ending]))q t Skip Run)as[Signal Heap].
 subst q;unfold invoke;rewrite Lookup.
 change(bind(step p(exec p(Datatypes.S fuel))(valueAtBody skipName)(State(heap s)(localsInit[index;ending])))
  (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=
  Ok([valueAtValue(heap s)index ending],s)).
 rewrite Run;cbn[bind retVal heap locals localsInit nth];rewrite Heap;destruct s;reflexivity.
Qed.
End AguaLFrontValueAtComplete.
Print Assumptions AguaLFrontValueAtComplete.value_at_complete.
