(** Complete actual single-escape decoding: simple escapes, hexadecimal
    code points, replacement characters, and paired high surrogates. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLFrontByteIn AguaLFrontHexValue
  AguaLFrontHexCode AguaLFrontHexModel AguaLFrontHexExecution AguaLFrontEscapeCode AguaLFrontEscapeModel AguaLFrontEscapeSur.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLFrontByteIn AguaLFrontHexValue
  AguaLFrontHexCode AguaLFrontHexModel AguaLFrontHexExecution AguaLFrontEscapeCode AguaLFrontEscapeModel AguaLFrontEscapeSur.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeOne.
Local Opaque word byte U W add sub eqb frontByteAt frontHex4Model escapeSurModel.
Ltac escape_hex4 Run Bytes Hex Name :=
  multimatch type of Run with context[invoke ?p (exec ?p ?fuel) ?name [?index;?ending] ?state] =>
    let Call:=fresh "HexCall" in let vs:=fresh "vs" in let after:=fresh "after" in let error:=fresh "error" in
    destruct(invoke p (exec p fuel) name [index;ending] state) as [[vs after]|error] eqn:Call;
    cbn [bind] in Run;[|discriminate];
    let Values:=fresh "Values" in let Same:=fresh "Same" in
    destruct(front_hex4_invoke p fuel name _ _ state index ending vs after Name Bytes Hex Call) as [Values Same];
    subst vs after;
    let Digits:=fresh "Digits" in let value:=fresh "value" in
    destruct(frontHex4Model (heap state) ending index) as [value|] eqn:Digits;
    cbn [heap setLoc locals Nat.eqb] in Digits;try rewrite Digits;
    cbn [frontHexResult] in Run;escape_reduce Run
  end.
Ltac escape_surrogate Run Bytes Hex Hex3 Sur :=
  multimatch type of Run with context[invoke ?p (exec ?p ?fuel) ?name [?index;?ending;?high] ?state] =>
    let Call:=fresh "SurCall" in let vs:=fresh "vs" in let after:=fresh "after" in let error:=fresh "error" in
    destruct(invoke p (exec p fuel) name [index;ending;high] state) as [[vs after]|error] eqn:Call;
    cbn [bind] in Run;[|discriminate];
    let Values:=fresh "Values" in let Same:=fresh "Same" in
    destruct(escape_sur_invoke p fuel name _ _ _ state index ending high vs after Sur Bytes Hex Hex3 Call) as [Values Same];
    subst vs after;
    let Pair:=fresh "Pair" in let cp:=fresh "cp" in let next:=fresh "next" in
    destruct(escapeSurModel (heap state) ending index high) as [cp next] eqn:Pair;
    cbn [heap setLoc locals Nat.eqb] in Pair;try rewrite Pair;escape_reduce Run
  end.
Theorem escape_one_body p fuel byteName valueName hex3Name hex4Name surName s signal final :
  lookup p byteName=Some exactFrontByteIn -> lookup p valueName=Some exactFrontHexValue ->
  lookup p hex3Name=Some(exactFrontHex3 byteName valueName) ->
  lookup p hex4Name=Some(exactFrontHex4 byteName valueName) ->
  lookup p surName=Some(exactEscapeSur byteName hex3Name) ->
  step p (exec p fuel) (escapeOneBody byteName hex4Name surName) s=Ok(signal,final) ->
  signal=Returned(escapeOneModel (heap s) (locals s 1) (locals s 0)) /\ heap final=heap s.
Proof.
  intros Bytes Hex Hex3 Hex4 Sur Run;unfold escapeOneBody,escapeSimple in Run;unfold escapeOneModel.
  escape_reduce Run.
  all: repeat first[escape_byte Run Bytes|escape_hex4 Run Bytes Hex Hex4|
    escape_surrogate Run Bytes Hex Hex3 Sur|escape_branch Run].
  all: injection Run as Signal Output;subst signal final;cbn [andb orb negb];split;[reflexivity|reflexivity].
Qed.
Theorem escape_one_invoke p fuel name byteName valueName hex3Name hex4Name surName s index ending values final :
  lookup p name=Some(exactEscapeOne byteName hex4Name surName) ->
  lookup p byteName=Some exactFrontByteIn -> lookup p valueName=Some exactFrontHexValue ->
  lookup p hex3Name=Some(exactFrontHex3 byteName valueName) ->
  lookup p hex4Name=Some(exactFrontHex4 byteName valueName) ->
  lookup p surName=Some(exactEscapeSur byteName hex3Name) ->
  invoke p (exec p fuel) name [index;ending] s=Ok(values,final) ->
  values=escapeOneModel (heap s) ending index /\ final=s.
Proof.
  intros Lookup Bytes Hex Hex3 Hex4 Sur Run;apply invoke_body with(fd:=exactEscapeOne byteName hex4Name surName) in Run;[|exact Lookup].
  destruct Run as [signal [last [Body [Values Final]]]];destruct fuel as [|fuel];[discriminate|].
  change(step p (exec p fuel) (escapeOneBody byteName hex4Name surName) (State(heap s)(localsInit[index;ending]))=Ok(signal,last)) in Body.
  destruct(escape_one_body p fuel byteName valueName hex3Name hex4Name surName (State(heap s)(localsInit[index;ending]))
    signal last Bytes Hex Hex3 Hex4 Sur Body) as [Signal Memory].
  subst signal;split;[exact Values|rewrite Memory in Final;destruct s;exact Final].
Qed.
Print Assumptions escape_one_invoke.
End AguaLFrontEscapeOne.
