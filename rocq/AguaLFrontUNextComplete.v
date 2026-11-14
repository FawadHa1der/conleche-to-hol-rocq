(** The actual surrogate-continuation helper always completes its bounded
    lookahead and hexadecimal calls, including malformed-pair fallback. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontByteIn AguaLFrontHexValue
 AguaLFrontHexCode AguaLFrontHexModel AguaLFrontHexComplete AguaLFrontEscapeLeafComplete
 AguaLFrontUNextCode AguaLFrontUNextExecution.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontByteIn AguaLFrontHexValue
 AguaLFrontHexCode AguaLFrontHexModel AguaLFrontHexComplete AguaLFrontEscapeLeafComplete
 AguaLFrontUNextCode AguaLFrontUNextExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUNextComplete.
Local Opaque word byte U W add sub eqb frontByteAt frontHex3Model.
Theorem u_next_body_exists p fuel byteName valueName hexName s:
 lookup p byteName=Some exactFrontByteIn ->lookup p valueName=Some exactFrontHexValue ->
 lookup p hexName=Some(exactFrontHex3 byteName valueName) ->
 U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 exists q t,step p(exec p(Datatypes.S(Datatypes.S fuel)))(uNextBody byteName hexName)s=Ok(q,t).
Proof.
 intros Bytes Hex Name Bound;unfold uNextBody,uNextAfter6,uNextAt.
 repeat first[
 progress cbn[step evalC evalE evalArgs evalCmp evalBin bind setLocs setLoc hd tl locals heap Nat.eqb frontHexResult]
 |progress change(eqb(W 1)(W 0))with false
 |progress rewrite X64Words.eqb_refl
 |multimatch goal with |-context[invoke ?p(exec ?p(Datatypes.S(Datatypes.S ?fuel)))?name[?index;?ending]?s]=>
   rewrite(front_hex3_complete p fuel name byteName valueName s index ending Name Bytes Hex
    ltac:(cbn[setLoc heap locals Nat.eqb];exact Bound))end
 |multimatch goal with |-context[invoke ?p(exec ?p(Datatypes.S ?fuel))?name[?index;?ending]?s]=>
   rewrite(front_byte_complete p fuel name s index ending Bytes ltac:(cbn[setLoc heap locals Nat.eqb];exact Bound))end
 |match goal with |-context[frontHex3Model ?m ?ending ?index]=>destruct(frontHex3Model m ending index)eqn:? end
 |match goal with |-context[if ?test then _ else _]=>destruct test eqn:? end
 |solve[eauto]].
Qed.
Theorem u_next_complete p fuel name byteName valueName hexName s index ending high:
 lookup p name=Some(exactUNext byteName hexName) ->
 lookup p byteName=Some exactFrontByteIn ->lookup p valueName=Some exactFrontHexValue ->
 lookup p hexName=Some(exactFrontHex3 byteName valueName) ->
 U ending<=Z.of_nat(List.length(bytes(heap s)243)) ->
 invoke p(exec p(Datatypes.S(Datatypes.S(Datatypes.S fuel))))name[index;ending;high]s=
 Ok([uNextModel(heap s)ending index high],s).
Proof.
 intros Name Bytes Hex Three Bound.
 destruct(u_next_body_exists p fuel byteName valueName hexName(State(heap s)(localsInit[index;ending;high]))
  Bytes Hex Three Bound)as[q[t Body]].
 destruct(u_next_body p(Datatypes.S(Datatypes.S fuel))byteName valueName hexName
  (State(heap s)(localsInit[index;ending;high]))q t Bytes Hex Three Body)as[Signal Heap].
 unfold invoke;rewrite Name.
 change(bind(step p(exec p(Datatypes.S(Datatypes.S fuel)))(uNextBody byteName hexName)
  (State(heap s)(localsInit[index;ending;high])))
 (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=
 Ok([uNextModel(heap s)ending index high],s)).
 rewrite Body;cbn[bind];subst q;cbn[retVal localsInit locals heap Nat.eqb hd tl];rewrite Heap;destruct s;reflexivity.
Qed.
End AguaLFrontUNextComplete.
Print Assumptions AguaLFrontUNextComplete.u_next_complete.
