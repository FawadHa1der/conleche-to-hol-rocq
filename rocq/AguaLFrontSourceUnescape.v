(** Complete actual unescape call agrees with source escape decoding and
    UTF8 validity. Helper contracts are discharged from exact definitions. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode
  AguaLFrontUtf8CharCode AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidTail AguaLFrontUNextCode
  AguaLFrontUnescapeCode AguaLFrontUnescapeContracts AguaLFrontUnescapeExecution AguaLFrontSourceUnescapeModel.
Import ListNotations X64Words AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode
  AguaLFrontUtf8CharCode AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidTail AguaLFrontUNextCode
  AguaLFrontUnescapeCode AguaLFrontUnescapeContracts AguaLFrontUnescapeExecution AguaLFrontSourceUnescapeModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceUnescape.
Local Opaque word byte U W.
Theorem unescape_source_invoke p fuel name validName charName byteName valueName hex4Name hex3Name nextName
  state index ending values final :
  lookup p name=Some(exactUnescape validName byteName hex4Name nextName) ->
  lookup p validName=Some(exactUtf8Valid asciiClasses charName) -> lookup p charName=Some exactUtf8Char ->
  lookup p byteName=Some exactFrontByteIn -> lookup p valueName=Some exactFrontHexValue ->
  lookup p hex4Name=Some(exactFrontHex4 byteName valueName) -> lookup p hex3Name=Some(exactFrontHex3 byteName valueName) ->
  lookup p nextName=Some(exactUNext byteName hex3Name) ->
  U index<=U ending -> U ending<=Z.of_nat(List.length(bytes(heap state)243)) ->
  Z.of_nat(List.length(bytes(heap state)243))<wordModulus -> U ending+4<wordModulus ->
  invoke p(exec p fuel)name[index;ending]state=Ok(values,final) ->
  values=[if sourceUnescape(heap state)ending index then W 1 else W 0] /\ final=state.
Proof.
  intros Name Valid Char Bytes Value Four Three Next Order End Length Room Run.
  assert(Validated:Utf8ValidContract p asciiClasses validName).
  { apply(utf8_valid_contract p asciiClasses validName charName);[exact Valid|apply utf8_char_contract;exact Char]. }
  assert(Advanced:UNextContract p nextName).
  { apply(u_next_contract p nextName byteName valueName hex3Name);assumption. }
  destruct(unescape_invoke p fuel asciiClasses name validName byteName valueName hex4Name nextName
    state index ending values final Name Validated Bytes Value Four Advanced Run)as[result[Values[Same Model]]].
  pose proof(unescape_source_model fuel(heap state)index ending result Order End Length Room Model)as Result.
  rewrite Values,Result;split;[reflexivity|exact Same].
Qed.
Print Assumptions unescape_source_invoke.
End AguaLFrontSourceUnescape.
