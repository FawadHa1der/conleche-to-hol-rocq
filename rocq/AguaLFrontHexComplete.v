(** Both actual hexadecimal decoders construct their bounded-reader and
    digit-classifier calls, preserving every early rejection branch. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontByteIn AguaLFrontHexValue
 AguaLFrontHexCode AguaLFrontHexModel AguaLFrontHexExecution AguaLFrontEscapeLeafComplete.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontByteIn AguaLFrontHexValue
 AguaLFrontHexCode AguaLFrontHexModel AguaLFrontHexExecution AguaLFrontEscapeLeafComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHexComplete.
Local Opaque word byte U W add sub eqb frontByteAt frontHexNibble.
Ltac complete_hex Bytes Hex Bound :=
 repeat first[
 progress cbn[frontHexRead step evalC evalE evalArgs evalCmp evalBin bind setLocs setLoc hd tl locals heap Nat.eqb Z.eqb frontHexResult]
 |progress change(eqb(W 1)(W 0))with false
 |progress rewrite X64Words.eqb_refl
 |multimatch goal with |-context[invoke ?p(exec ?p(Datatypes.S ?fuel))?name[?index;?ending]?s]=>
   rewrite(front_byte_complete p fuel name s index ending Bytes ltac:(cbn[setLoc heap locals Nat.eqb];exact Bound))end
 |multimatch goal with |-context[invoke ?p(exec ?p(Datatypes.S ?fuel))?name[?cp]?s]=>
   rewrite(front_hex_value_complete p fuel name s cp Hex)end
 |match goal with |-context[frontHexNibble ?cp]=>destruct(frontHexNibble cp)eqn:? end
 |solve[eauto]].
Theorem front_hex3_body_exists p fuel byteName hexName s:
 lookup p byteName=Some exactFrontByteIn ->lookup p hexName=Some exactFrontHexValue ->
 U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 exists q t,step p(exec p(Datatypes.S fuel))(frontHex3Body byteName hexName)s=Ok(q,t).
Proof. intros Bytes Hex Bound;unfold frontHex3Body;complete_hex Bytes Hex Bound. Qed.
Theorem front_hex4_body_exists p fuel byteName hexName s:
 lookup p byteName=Some exactFrontByteIn ->lookup p hexName=Some exactFrontHexValue ->
 U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 exists q t,step p(exec p(Datatypes.S fuel))(frontHex4Body byteName hexName)s=Ok(q,t).
Proof. intros Bytes Hex Bound;unfold frontHex4Body;complete_hex Bytes Hex Bound. Qed.
Theorem front_hex3_complete p fuel name byteName hexName s index ending:
 lookup p name=Some(exactFrontHex3 byteName hexName) ->
 lookup p byteName=Some exactFrontByteIn ->lookup p hexName=Some exactFrontHexValue ->
 U ending<=Z.of_nat(List.length(bytes(heap s)243)) ->
 invoke p(exec p(Datatypes.S(Datatypes.S fuel)))name[index;ending]s=
 Ok(frontHexResult(frontHex3Model(heap s)ending index),s).
Proof.
 intros Name Bytes Hex Bound.
 destruct(front_hex3_body_exists p fuel byteName hexName(State(heap s)(localsInit[index;ending]))Bytes Hex Bound)
 as[q[t Body]].
 destruct(front_hex3_body p(Datatypes.S fuel)byteName hexName(State(heap s)(localsInit[index;ending]))q t Bytes Hex Body)
 as[Signal Heap].
 unfold invoke;rewrite Name.
 change(bind(step p(exec p(Datatypes.S fuel))(frontHex3Body byteName hexName)(State(heap s)(localsInit[index;ending])))
 (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=
 Ok(frontHexResult(frontHex3Model(heap s)ending index),s)).
 rewrite Body;cbn[bind];subst q;cbn[retVal localsInit locals heap Nat.eqb hd tl];rewrite Heap;destruct s;reflexivity.
Qed.
Theorem front_hex4_complete p fuel name byteName hexName s index ending:
 lookup p name=Some(exactFrontHex4 byteName hexName) ->
 lookup p byteName=Some exactFrontByteIn ->lookup p hexName=Some exactFrontHexValue ->
 U ending<=Z.of_nat(List.length(bytes(heap s)243)) ->
 invoke p(exec p(Datatypes.S(Datatypes.S fuel)))name[index;ending]s=
 Ok(frontHexResult(frontHex4Model(heap s)ending index),s).
Proof.
 intros Name Bytes Hex Bound.
 destruct(front_hex4_body_exists p fuel byteName hexName(State(heap s)(localsInit[index;ending]))Bytes Hex Bound)
 as[q[t Body]].
 destruct(front_hex4_body p(Datatypes.S fuel)byteName hexName(State(heap s)(localsInit[index;ending]))q t Bytes Hex Body)
 as[Signal Heap].
 unfold invoke;rewrite Name.
 change(bind(step p(exec p(Datatypes.S fuel))(frontHex4Body byteName hexName)(State(heap s)(localsInit[index;ending])))
 (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=
 Ok(frontHexResult(frontHex4Model(heap s)ending index),s)).
 rewrite Body;cbn[bind];subst q;cbn[retVal localsInit locals heap Nat.eqb hd tl];rewrite Heap;destruct s;reflexivity.
Qed.
End AguaLFrontHexComplete.
Print Assumptions AguaLFrontHexComplete.front_hex3_complete.
Print Assumptions AguaLFrontHexComplete.front_hex4_complete.
