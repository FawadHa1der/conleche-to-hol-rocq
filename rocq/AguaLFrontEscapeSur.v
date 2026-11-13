(** The actual high-surrogate continuation, including every replacement
    character branch, is read-only and computes the physical input model. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLFrontByteIn AguaLFrontHexValue
  AguaLFrontHexCode AguaLFrontHexModel AguaLFrontHexExecution AguaLFrontEscapeCode AguaLFrontEscapeModel.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLFrontByteIn AguaLFrontHexValue
  AguaLFrontHexCode AguaLFrontHexModel AguaLFrontHexExecution AguaLFrontEscapeCode AguaLFrontEscapeModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeSur.
Local Opaque word byte U W add sub eqb frontByteAt frontHex3Model.
Ltac escape_reduce Run :=
  cbn [escapeNext escapePair step evalC evalE evalArgs evalCmp evalBin bind setLocs setLoc hd tl locals heap Nat.eqb Z.eqb] in Run;
  try change (eqb(W 1)(W 0)) with false in Run;
  try rewrite X64Words.eqb_refl in Run;
  cbn [escapeNext escapePair step evalC evalE evalArgs evalCmp evalBin bind setLocs setLoc hd tl locals heap Nat.eqb Z.eqb negb] in Run.
Ltac escape_byte Run Bytes :=
  multimatch type of Run with context[invoke ?p (exec ?p ?fuel) ?name [?index;?ending] ?state] =>
    let Call:=fresh "ByteCall" in let vs:=fresh "vs" in let after:=fresh "after" in let error:=fresh "error" in
    destruct(invoke p (exec p fuel) name [index;ending] state) as [[vs after]|error] eqn:Call;
    cbn [bind] in Run;[|discriminate];
    let Values:=fresh "Values" in let Same:=fresh "Same" in
    destruct(front_byte_in_invoke p fuel name state index ending vs after Bytes Call) as [Values Same];
    subst vs after;escape_reduce Run
  end.
Ltac escape_hex3 Run Bytes Hex Name :=
  multimatch type of Run with context[invoke ?p (exec ?p ?fuel) ?name [?index;?ending] ?state] =>
    let Call:=fresh "HexCall" in let vs:=fresh "vs" in let after:=fresh "after" in let error:=fresh "error" in
    destruct(invoke p (exec p fuel) name [index;ending] state) as [[vs after]|error] eqn:Call;
    cbn [bind] in Run;[|discriminate];
    let Values:=fresh "Values" in let Same:=fresh "Same" in
    destruct(front_hex3_invoke p fuel name _ _ state index ending vs after Name Bytes Hex Call) as [Values Same];
    subst vs after;
    let Digits:=fresh "Digits" in let value:=fresh "value" in
    destruct(frontHex3Model (heap state) ending index) as [value|] eqn:Digits;
    cbn [heap setLoc locals Nat.eqb] in Digits;try rewrite Digits;
    cbn [frontHexResult] in Run;escape_reduce Run
  end.
Ltac escape_branch Run :=
  multimatch type of Run with
  | context[eqb ?a ?b] => destruct(eqb a b) eqn:?;escape_reduce Run
  | context[?a <? ?b] => destruct(a <? b) eqn:?;escape_reduce Run
  | context[?a <=? ?b] => destruct(a <=? b) eqn:?;escape_reduce Run
  end.
Theorem escape_sur_body p fuel byteName valueName hexName s signal final :
  lookup p byteName=Some exactFrontByteIn -> lookup p valueName=Some exactFrontHexValue ->
  lookup p hexName=Some(exactFrontHex3 byteName valueName) ->
  step p (exec p fuel) (escapeSurBody byteName hexName) s=Ok(signal,final) ->
  signal=Returned[fst(escapeSurModel (heap s) (locals s 1) (locals s 0) (locals s 2));
    snd(escapeSurModel (heap s) (locals s 1) (locals s 0) (locals s 2))] /\ heap final=heap s.
Proof.
  intros Bytes Hex Name Run;unfold escapeSurBody in Run;unfold escapeSurModel.
  escape_reduce Run.
  all: repeat first[escape_byte Run Bytes|escape_hex3 Run Bytes Hex Name|escape_branch Run].
  all: injection Run as Signal Output;subst signal final;cbn [andb orb];split;[reflexivity|reflexivity].
Qed.
Theorem escape_sur_invoke p fuel name byteName valueName hexName s index ending high values final :
  lookup p name=Some(exactEscapeSur byteName hexName) ->
  lookup p byteName=Some exactFrontByteIn -> lookup p valueName=Some exactFrontHexValue ->
  lookup p hexName=Some(exactFrontHex3 byteName valueName) ->
  invoke p (exec p fuel) name [index;ending;high] s=Ok(values,final) ->
  values=[fst(escapeSurModel (heap s) ending index high);snd(escapeSurModel (heap s) ending index high)] /\ final=s.
Proof.
  intros Lookup Bytes Hex Name Run;apply invoke_body with(fd:=exactEscapeSur byteName hexName) in Run;[|exact Lookup].
  destruct Run as [signal [last [Body [Values Final]]]];destruct fuel as [|fuel];[discriminate|].
  change(step p (exec p fuel) (escapeSurBody byteName hexName) (State(heap s)(localsInit[index;ending;high]))=Ok(signal,last)) in Body.
  destruct(escape_sur_body p fuel byteName valueName hexName (State(heap s)(localsInit[index;ending;high])) signal last Bytes Hex Name Body)
    as [Signal Memory].
  subst signal;split;[exact Values|rewrite Memory in Final;destruct s;exact Final].
Qed.
Print Assumptions escape_sur_invoke.
End AguaLFrontEscapeSur.
