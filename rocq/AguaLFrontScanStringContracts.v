(** Ordinary helper contracts used by scan_string, all derived from
    independently proved actual function invocation theorems. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode
  AguaLFrontStrCloseCode AguaLFrontStrCloseExecution AguaLFrontHasEscapeCode AguaLFrontHasEscapeExecution
  AguaLFrontUnescapeCode AguaLFrontUnescapeContracts AguaLFrontUnescapeExecution.
Import ListNotations X64Words AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode
  AguaLFrontStrCloseCode AguaLFrontStrCloseExecution AguaLFrontHasEscapeCode AguaLFrontHasEscapeExecution
  AguaLFrontUnescapeCode AguaLFrontUnescapeContracts AguaLFrontUnescapeExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontScanStringContracts.
Definition StrCloseContract p classes name:=forall fuel state index values final,
  invoke p(exec p fuel)name[index]state=Ok(values,final) ->
  exists value,values=[value] /\ final=state /\ strCloseModel fuel(heap state)classes index=Some value.
Lemma str_close_contract p classes name : lookup p name=Some(exactStrClose classes) -> StrCloseContract p classes name.
Proof. intros Lookup fuel state index values final;apply str_close_invoke;exact Lookup. Qed.
Definition HasEscapeContract p classes name:=forall fuel state index ending values final,
  invoke p(exec p fuel)name[index;ending]state=Ok(values,final) ->
  values=[hasEscapeValue(heap state)classes index ending] /\ final=state.
Lemma has_escape_contract p classes name : lookup p name=Some(exactHasEscape classes) -> HasEscapeContract p classes name.
Proof. intros Lookup fuel state index ending values final;apply has_escape_invoke;exact Lookup. Qed.
Definition UnescapeContract p classes name:=forall fuel state index ending values final,
  invoke p(exec p fuel)name[index;ending]state=Ok(values,final) ->
  exists value,values=[value] /\ final=state /\ unescapeModel fuel(heap state)classes index ending=Some value.
Lemma unescape_contract p classes name validName byteName valueName hexName nextName :
  lookup p name=Some(exactUnescape validName byteName hexName nextName) -> Utf8ValidContract p classes validName ->
  lookup p byteName=Some exactFrontByteIn -> lookup p valueName=Some exactFrontHexValue ->
  lookup p hexName=Some(exactFrontHex4 byteName valueName) -> UNextContract p nextName -> UnescapeContract p classes name.
Proof.
  intros Name Valid Bytes Value Hex Next fuel state index ending values final;
    apply(unescape_invoke p fuel classes name validName byteName valueName hexName nextName);assumption.
Qed.
Print Assumptions unescape_contract.
End AguaLFrontScanStringContracts.
