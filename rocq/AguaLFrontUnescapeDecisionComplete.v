(** Every reached validating escape decision executes its real bounded
    reader, four-digit decoder and surrogate-continuation calls. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontByteIn AguaLFrontHexValue
 AguaLFrontHexCode AguaLFrontHexModel AguaLFrontHexComplete AguaLFrontEscapeLeafComplete
 AguaLFrontUNextCode AguaLFrontUNextComplete AguaLFrontUnescapeCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontByteIn AguaLFrontHexValue
 AguaLFrontHexCode AguaLFrontHexModel AguaLFrontHexComplete AguaLFrontEscapeLeafComplete
 AguaLFrontUNextCode AguaLFrontUNextComplete AguaLFrontUnescapeCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUnescapeDecisionComplete.
Local Opaque word byte U W add sub eqb frontByteAt frontHex4Model uNextModel.
Ltac complete_escape_calls Bytes Hex Four Three Next Bound :=
 repeat first[
 progress cbn[step evalC evalE evalArgs evalCmp evalBin bind setLocs setLoc hd tl locals heap Nat.eqb frontHexResult]
 |progress change(eqb(W 1)(W 0))with false
 |progress rewrite X64Words.eqb_refl
 |multimatch goal with |-context[invoke ?p(exec ?p(Datatypes.S(Datatypes.S(Datatypes.S ?fuel))))?name[?index;?ending;?high]?s]=>
   rewrite(u_next_complete p fuel name _ _ _ s index ending high Next Bytes Hex Three
    ltac:(cbn[setLoc heap locals Nat.eqb];exact Bound))end
 |multimatch goal with |-context[invoke ?p(exec ?p(Datatypes.S(Datatypes.S ?fuel)))?name[?index;?ending]?s]=>
   rewrite(front_hex4_complete p fuel name _ _ s index ending Four Bytes Hex
    ltac:(cbn[setLoc heap locals Nat.eqb];exact Bound))end
 |multimatch goal with |-context[invoke ?p(exec ?p(Datatypes.S ?fuel))?name[?index;?ending]?s]=>
   rewrite(front_byte_complete p fuel name s index ending Bytes ltac:(cbn[setLoc heap locals Nat.eqb];exact Bound))end
 |match goal with |-context[frontHex4Model ?m ?ending ?index]=>destruct(frontHex4Model m ending index)eqn:? end
 |match goal with |-context[if ?test then _ else _]=>destruct test eqn:? end
 |solve[eauto]].
Theorem unescape_decision_exists p fuel byteName valueName hexName threeName nextName s:
 lookup p byteName=Some exactFrontByteIn ->lookup p valueName=Some exactFrontHexValue ->
 lookup p hexName=Some(exactFrontHex4 byteName valueName) ->
 lookup p threeName=Some(exactFrontHex3 byteName valueName) ->
 lookup p nextName=Some(exactUNext byteName threeName) ->
 U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 exists q t,step p(exec p(Datatypes.S(Datatypes.S(Datatypes.S fuel))))(unescapeDecision hexName nextName)s=Ok(q,t).
Proof.
 intros Bytes Hex Four Three Next Bound;unfold unescapeDecision,unescapeSimple,unescapeAt.
 complete_escape_calls Bytes Hex Four Three Next Bound.
Qed.
Theorem unescape_decode_exists p fuel byteName valueName hexName threeName nextName s:
 lookup p byteName=Some exactFrontByteIn ->lookup p valueName=Some exactFrontHexValue ->
 lookup p hexName=Some(exactFrontHex4 byteName valueName) ->
 lookup p threeName=Some(exactFrontHex3 byteName valueName) ->
 lookup p nextName=Some(exactUNext byteName threeName) ->
 U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 exists q t,step p(exec p(Datatypes.S(Datatypes.S(Datatypes.S fuel))))(unescapeDecode byteName hexName nextName)s=Ok(q,t).
Proof.
 intros Bytes Hex Four Three Next Bound;unfold unescapeDecode,unescapeDecision,unescapeSimple,unescapeAt.
 complete_escape_calls Bytes Hex Four Three Next Bound.
Qed.
End AguaLFrontUnescapeDecisionComplete.
Print Assumptions AguaLFrontUnescapeDecisionComplete.unescape_decode_exists.
