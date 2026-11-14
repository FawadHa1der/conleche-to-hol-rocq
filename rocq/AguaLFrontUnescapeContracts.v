(** All helper contracts follow from their actual ordinary invocation
    proofs. The validator retains its finite fuel result explicitly. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode
  AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidTail AguaLFrontUtf8ValidExecution
  AguaLFrontUNextCode AguaLFrontUNextExecution.
Import ListNotations X64Words AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode
  AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidTail AguaLFrontUtf8ValidExecution
  AguaLFrontUNextCode AguaLFrontUNextExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUnescapeContracts.
Definition Utf8ValidContract p classes name:=forall fuel state index ending values final,
  invoke p(exec p fuel)name[index;ending]state=Ok(values,final) ->
  exists value,values=[value] /\ final=state /\ utf8ValidModel fuel(heap state)classes index ending=Some value.
Lemma utf8_valid_contract p classes name charName :
  lookup p name=Some(exactUtf8Valid classes charName) -> Utf8CharContract p charName ->
  Utf8ValidContract p classes name.
Proof. intros Name Char fuel state index ending values final;apply(utf8_valid_invoke p fuel classes name charName);assumption. Qed.
Definition UNextContract p name:=forall fuel state index ending high values final,
  invoke p(exec p fuel)name[index;ending;high]state=Ok(values,final) ->
  values=[uNextModel(heap state)ending index high] /\ final=state.
Lemma u_next_contract p name byteName valueName hexName :
  lookup p name=Some(exactUNext byteName hexName) ->
  lookup p byteName=Some exactFrontByteIn -> lookup p valueName=Some exactFrontHexValue ->
  lookup p hexName=Some(exactFrontHex3 byteName valueName) -> UNextContract p name.
Proof. intros Name Bytes Hex Three fuel state index ending high values final;apply(u_next_invoke p fuel name byteName valueName hexName);assumption. Qed.
Print Assumptions utf8_valid_contract.
Print Assumptions u_next_contract.
End AguaLFrontUnescapeContracts.
