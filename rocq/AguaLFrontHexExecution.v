(** Compose the actual reader/classifier calls in both hexadecimal helpers. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLFrontByteIn AguaLFrontHexValue
  AguaLFrontHexCode AguaLFrontHexModel.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLFrontByteIn AguaLFrontHexValue
  AguaLFrontHexCode AguaLFrontHexModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHexExecution.
Local Opaque word byte U W add sub eqb frontByteAt frontHexNibble.
Ltac hex_reduce Run :=
  cbn [frontHexRead step evalC evalE evalArgs evalCmp evalBin bind setLocs setLoc hd tl locals heap Nat.eqb Z.eqb] in Run;
  try change (eqb (W 1) (W 0)) with false in Run;
  try rewrite X64Words.eqb_refl in Run;
  cbn [step evalC evalE evalArgs evalCmp evalBin bind setLocs setLoc hd tl locals heap Nat.eqb Z.eqb] in Run.
Ltac hex_calls Run Bytes Hex :=
  first [
    multimatch type of Run with context[invoke ?p (exec ?p ?fuel) ?name [?index;?ending] ?state] =>
      let Call:=fresh "ByteCall" in let vs:=fresh "vs" in let after:=fresh "after" in let error:=fresh "error" in
      destruct(invoke p (exec p fuel) name [index;ending] state) as [[vs after]|error] eqn:Call;
      try rewrite Call in Run;cbn [bind] in Run;[|discriminate];
      let Values:=fresh "Values" in let Same:=fresh "Same" in
      destruct(front_byte_in_invoke p fuel name state index ending vs after Bytes Call) as [Values Same];
      subst vs after;hex_reduce Run
    end |
    multimatch type of Run with context[invoke ?p (exec ?p ?fuel) ?name [?cp] ?state] =>
      let Call:=fresh "HexCall" in let vs:=fresh "vs" in let after:=fresh "after" in let error:=fresh "error" in
      destruct(invoke p (exec p fuel) name [cp] state) as [[vs after]|error] eqn:Call;
      try rewrite Call in Run;cbn [bind] in Run;[|discriminate];
      let Values:=fresh "Values" in let Same:=fresh "Same" in
      destruct(front_hex_value_invoke p fuel name state cp vs after Hex Call) as [Values Same];
      subst vs after;
      let Nibble:=fresh "Nibble" in let digit:=fresh "digit" in destruct(frontHexNibble cp) as [digit|] eqn:Nibble;
      cbn [frontHexResult] in Run;hex_reduce Run
    end ].
Theorem front_hex3_body p fuel byteName hexName s signal final :
  lookup p byteName=Some exactFrontByteIn -> lookup p hexName=Some exactFrontHexValue ->
  step p (exec p fuel) (frontHex3Body byteName hexName) s=Ok(signal,final) ->
  signal=Returned(frontHexResult(frontHex3Model (heap s) (locals s 1) (locals s 0))) /\ heap final=heap s.
Proof.
  intros Bytes Hex Run;unfold frontHex3Body in Run;unfold frontHex3Model.
  hex_reduce Run.
  all: repeat (hex_calls Run Bytes Hex).
  all: injection Run as Signal Output;subst signal final;split;[reflexivity|reflexivity].
Qed.
Theorem front_hex3_invoke p fuel name byteName hexName s index ending values final :
  lookup p name=Some(exactFrontHex3 byteName hexName) ->
  lookup p byteName=Some exactFrontByteIn -> lookup p hexName=Some exactFrontHexValue ->
  invoke p (exec p fuel) name [index;ending] s=Ok(values,final) ->
  values=frontHexResult(frontHex3Model (heap s) ending index) /\ final=s.
Proof.
  intros Lookup Bytes Hex Run;apply invoke_body with(fd:=exactFrontHex3 byteName hexName) in Run;[|exact Lookup].
  destruct Run as [signal [last [Body [Values Final]]]];destruct fuel as [|fuel];[discriminate|].
  change(step p (exec p fuel) (frontHex3Body byteName hexName) (State(heap s)(localsInit[index;ending]))=Ok(signal,last)) in Body.
  destruct(front_hex3_body p fuel byteName hexName (State(heap s)(localsInit[index;ending])) signal last Bytes Hex Body)
    as [Signal Memory].
  subst signal;split;[exact Values|rewrite Memory in Final;destruct s;exact Final].
Qed.
Print Assumptions front_hex3_invoke.
Theorem front_hex4_body p fuel byteName hexName s signal final :
  lookup p byteName=Some exactFrontByteIn -> lookup p hexName=Some exactFrontHexValue ->
  step p (exec p fuel) (frontHex4Body byteName hexName) s=Ok(signal,final) ->
  signal=Returned(frontHexResult(frontHex4Model (heap s) (locals s 1) (locals s 0))) /\ heap final=heap s.
Proof.
  intros Bytes Hex Run;unfold frontHex4Body in Run;unfold frontHex4Model.
  hex_reduce Run.
  all: repeat (hex_calls Run Bytes Hex).
  all: injection Run as Signal Output;subst signal final;split;[reflexivity|reflexivity].
Qed.
Theorem front_hex4_invoke p fuel name byteName hexName s index ending values final :
  lookup p name=Some(exactFrontHex4 byteName hexName) ->
  lookup p byteName=Some exactFrontByteIn -> lookup p hexName=Some exactFrontHexValue ->
  invoke p (exec p fuel) name [index;ending] s=Ok(values,final) ->
  values=frontHexResult(frontHex4Model (heap s) ending index) /\ final=s.
Proof.
  intros Lookup Bytes Hex Run;apply invoke_body with(fd:=exactFrontHex4 byteName hexName) in Run;[|exact Lookup].
  destruct Run as [signal [last [Body [Values Final]]]];destruct fuel as [|fuel];[discriminate|].
  change(step p (exec p fuel) (frontHex4Body byteName hexName) (State(heap s)(localsInit[index;ending]))=Ok(signal,last)) in Body.
  destruct(front_hex4_body p fuel byteName hexName (State(heap s)(localsInit[index;ending])) signal last Bytes Hex Body)
    as [Signal Memory].
  subst signal;split;[exact Values|rewrite Memory in Final;destruct s;exact Final].
Qed.
Print Assumptions front_hex4_invoke.
End AguaLFrontHexExecution.
