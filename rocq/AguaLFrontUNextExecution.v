(** Ordinary bounded byte and hex calls establish the complete actual
    Unicode continuation cursor, including all replacement fallbacks. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLFrontByteIn AguaLFrontHexValue
  AguaLFrontHexCode AguaLFrontHexModel AguaLFrontHexExecution AguaLFrontEscapeSur AguaLFrontUNextCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLFrontByteIn AguaLFrontHexValue
  AguaLFrontHexCode AguaLFrontHexModel AguaLFrontHexExecution AguaLFrontEscapeSur AguaLFrontUNextCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUNextExecution.
Local Opaque word byte U W add sub eqb frontByteAt frontHex3Model.
Theorem u_next_body p fuel byteName valueName hexName s signal final :
  lookup p byteName=Some exactFrontByteIn -> lookup p valueName=Some exactFrontHexValue ->
  lookup p hexName=Some(exactFrontHex3 byteName valueName) ->
  step p(exec p fuel)(uNextBody byteName hexName)s=Ok(signal,final) ->
  signal=Returned[uNextModel(heap s)(locals s 1)(locals s 0)(locals s 2)] /\ heap final=heap s.
Proof.
  intros Bytes Hex Name Run;unfold uNextBody,uNextAfter6,uNextAt in Run;unfold uNextModel.
  escape_reduce Run.
  all:repeat first[escape_byte Run Bytes|escape_hex3 Run Bytes Hex Name|escape_branch Run].
  all:injection Run as Signal State;subst signal final;cbn[andb orb];split;reflexivity.
Qed.
Theorem u_next_invoke p fuel name byteName valueName hexName s index ending high values final :
  lookup p name=Some(exactUNext byteName hexName) ->
  lookup p byteName=Some exactFrontByteIn -> lookup p valueName=Some exactFrontHexValue ->
  lookup p hexName=Some(exactFrontHex3 byteName valueName) ->
  invoke p(exec p fuel)name[index;ending;high]s=Ok(values,final) ->
  values=[uNextModel(heap s)ending index high] /\ final=s.
Proof.
  intros Lookup Bytes Hex Name Run;apply invoke_body with(fd:=exactUNext byteName hexName)in Run;[|exact Lookup].
  destruct Run as[signal[last[Body[Values Final]]]];destruct fuel;[discriminate|].
  change(step p(exec p fuel)(uNextBody byteName hexName)(State(heap s)(localsInit[index;ending;high]))=Ok(signal,last))in Body.
  destruct(u_next_body p fuel byteName valueName hexName(State(heap s)(localsInit[index;ending;high]))signal last Bytes Hex Name Body)as[Signal Memory].
  subst signal;split;[exact Values|rewrite Memory in Final;destruct s;exact Final].
Qed.
Print Assumptions u_next_invoke.
End AguaLFrontUNextExecution.
