(** Actual escape-advancement branch, including ordinary byte/hex/u_next
    calls, early malformed escape returns, and all preserved local fields. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontByteIn AguaLFrontHexValue
  AguaLFrontHexCode AguaLFrontHexModel AguaLFrontHexExecution AguaLFrontEscapeSur
  AguaLFrontUNextCode AguaLFrontUnescapeCode AguaLFrontUnescapeContracts.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontByteIn AguaLFrontHexValue
  AguaLFrontHexCode AguaLFrontHexModel AguaLFrontHexExecution AguaLFrontEscapeSur
  AguaLFrontUNextCode AguaLFrontUnescapeCode AguaLFrontUnescapeContracts.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUnescapeDecode.
Local Opaque word byte U W add eqb frontByteAt frontHex4Model uNextModel.
Ltac unescape_hex4 Run Bytes Hex Name:=
  multimatch type of Run with context[invoke ?p(exec ?p ?fuel)?name[?index;?ending]?state]=>
    let Call:=fresh "HexCall"in let vs:=fresh "vs"in let after:=fresh "after"in let error:=fresh "error"in
    destruct(invoke p(exec p fuel)name[index;ending]state)as[[vs after]|error]eqn:Call;
    cbn[bind]in Run;[|discriminate];
    let Values:=fresh "Values"in let Same:=fresh "Same"in
    destruct(front_hex4_invoke p fuel name _ _ state index ending vs after Name Bytes Hex Call)as[Values Same];
    subst vs after;let Digits:=fresh "Digits"in let value:=fresh "value"in
    destruct(frontHex4Model(heap state)ending index)as[value|]eqn:Digits;
    cbn[heap setLoc locals Nat.eqb]in Digits;try rewrite Digits;
    cbn[frontHexResult]in Run;escape_reduce Run
  end.
Ltac unescape_next Run Next:=
  multimatch type of Run with context[invoke ?p(exec ?p ?fuel)?name[?index;?ending;?high]?state]=>
    let Call:=fresh "NextCall"in let vs:=fresh "vs"in let after:=fresh "after"in let error:=fresh "error"in
    destruct(invoke p(exec p fuel)name[index;ending;high]state)as[[vs after]|error]eqn:Call;
    cbn[bind]in Run;[|discriminate];
    let Values:=fresh "Values"in let Same:=fresh "Same"in
    destruct(Next fuel state index ending high vs after Call)as[Values Same];
    subst vs after;escape_reduce Run
  end.
Theorem unescape_decode p fuel byteName valueName hexName nextName s signal final :
  lookup p byteName=Some exactFrontByteIn -> lookup p valueName=Some exactFrontHexValue ->
  lookup p hexName=Some(exactFrontHex4 byteName valueName) -> UNextContract p nextName ->
  step p(exec p fuel)(unescapeDecode byteName hexName nextName)s=Ok(signal,final) ->
  heap final=heap s /\ locals final 1=locals s 1 /\ locals final 2=locals s 2 /\
  match unescapeDecodeModel(heap s)(locals s 1)(locals s 0)with
  |None=>signal=Returned[W 0]|Some next=>signal=Normal /\ locals final 0=next end.
Proof.
  intros Bytes Hex Name Next Run;unfold unescapeDecode,unescapeDecision,unescapeSimple,unescapeAt in Run;
    unfold unescapeDecodeModel,unescapeSimpleModel;escape_reduce Run.
  all:repeat first[escape_byte Run Bytes|unescape_hex4 Run Bytes Hex Name|unescape_next Run Next|escape_branch Run].
  all:injection Run as Signal State;subst signal final;cbn[andb orb];repeat split;reflexivity.
Qed.
Print Assumptions unescape_decode.
End AguaLFrontUnescapeDecode.
