(** Complete ordinary unescape invocation through its initial run cursor,
    finite loop, and final UTF8 check. All success and rejection values agree. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode
  AguaLFrontUtf8ValidCode AguaLFrontUnescapeCode AguaLFrontUnescapeContracts AguaLFrontUnescapeLoop.
Import ListNotations X64Words AguaL AguaLStage AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode
  AguaLFrontUtf8ValidCode AguaLFrontUnescapeCode AguaLFrontUnescapeContracts AguaLFrontUnescapeLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUnescapeExecution.
Local Opaque word byte U W unescapeLoop unescapeLoopModel utf8ValidModel.
Theorem unescape_body p fuel classes validName byteName valueName hexName nextName s signal final :
  Utf8ValidContract p classes validName ->
  lookup p byteName=Some exactFrontByteIn -> lookup p valueName=Some exactFrontHexValue ->
  lookup p hexName=Some(exactFrontHex4 byteName valueName) -> UNextContract p nextName ->
  step p(exec p fuel)(unescapeBody validName byteName hexName nextName)s=Ok(signal,final) ->
  exists value,signal=Returned[value] /\ heap final=heap s /\
    unescapeModel(Datatypes.S fuel)(heap s)classes(locals s 0)(locals s 1)=Some value.
Proof.
  intros Valid Bytes Hex Name Next Run;unfold unescapeBody in Run;cbn[step evalE bind]in Run.
  destruct(step p(exec p fuel)(unescapeLoop validName byteName hexName nextName)(setLoc s 2(locals s 0)))
    as[[r mid]|error]eqn:Loop;cbn[bind]in Run;[|discriminate].
  assert(LoopExec:exec p(Datatypes.S fuel)(unescapeLoop validName byteName hexName nextName)(setLoc s 2(locals s 0))=Ok(r,mid))by exact Loop.
  destruct(unescape_loop p classes validName byteName valueName hexName nextName Valid Bytes Hex Name Next
    (Datatypes.S fuel)(setLoc s 2(locals s 0))r mid LoopExec)as[result[Model[Memory[Ending Result]]]].
  cbn[heap locals setLoc Nat.eqb]in Model,Memory,Ending.
  unfold unescapeModel;rewrite Model;destruct result as[|index start].
  - subst r;cbn[bind]in Run;injection Run as Signal State;subst signal final;exists(W 0);auto.
  - destruct Result as[Normal[Index Start]];subst r;cbn[step evalArgs evalE bind]in Run.
    destruct(invoke p(exec p fuel)validName[locals mid 2;locals mid 1]mid)as[[values after]|error]eqn:Call;
      cbn[bind]in Run;[|discriminate].
    destruct(Valid fuel mid(locals mid 2)(locals mid 1)values after Call)as[value[Values[Same Validated]]];subst values after.
    cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Run.
    injection Run as Signal State;subst signal final;exists value;split;[reflexivity|split;[exact Memory|]].
    rewrite Memory,Start,Ending in Validated;exact Validated.
Qed.
Theorem unescape_invoke p fuel classes name validName byteName valueName hexName nextName s index ending values final :
  lookup p name=Some(exactUnescape validName byteName hexName nextName) ->
  Utf8ValidContract p classes validName ->
  lookup p byteName=Some exactFrontByteIn -> lookup p valueName=Some exactFrontHexValue ->
  lookup p hexName=Some(exactFrontHex4 byteName valueName) -> UNextContract p nextName ->
  invoke p(exec p fuel)name[index;ending]s=Ok(values,final) ->
  exists value,values=[value] /\ final=s /\ unescapeModel fuel(heap s)classes index ending=Some value.
Proof.
  intros Lookup Valid Bytes Hex Name Next Run;apply invoke_body with(fd:=exactUnescape validName byteName hexName nextName)in Run;[|exact Lookup].
  destruct Run as[signal[last[Body[Values Final]]]];destruct fuel;[discriminate|].
  change(step p(exec p fuel)(unescapeBody validName byteName hexName nextName)(State(heap s)(localsInit[index;ending]))=Ok(signal,last))in Body.
  destruct(unescape_body p fuel classes validName byteName valueName hexName nextName(State(heap s)(localsInit[index;ending]))signal last
    Valid Bytes Hex Name Next Body)as[value[Signal[Memory Model]]].
  subst signal;cbn[retVal]in Values;subst values final;exists value;split;[reflexivity|split;[|exact Model]].
  rewrite Memory;destruct s;reflexivity.
Qed.
Print Assumptions unescape_invoke.
End AguaLFrontUnescapeExecution.
