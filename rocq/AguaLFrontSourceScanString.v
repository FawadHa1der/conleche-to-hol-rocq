(** Actual scan_string invocation returns the exact source acceptance
    cursor or zero and preserves the entire physical state. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontStrCloseCode AguaLFrontEscapeLoopCode AguaLFrontUtf8ValidCode
  AguaLFrontUnescapeContracts AguaLFrontScanStringCode AguaLFrontScanStringContracts AguaLFrontScanStringExecution
  AguaLFrontSourceScanStringModel AguaLFrontSourceScanStringReadout.
Import ListNotations X64Words AguaL AguaLFrontStrCloseCode AguaLFrontEscapeLoopCode AguaLFrontUtf8ValidCode
  AguaLFrontUnescapeContracts AguaLFrontScanStringCode AguaLFrontScanStringContracts AguaLFrontScanStringExecution
  AguaLFrontSourceScanStringModel AguaLFrontSourceScanStringReadout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceScanString.
Local Opaque word byte U W.
Theorem scan_string_source_invoke p fuel name closeName hasName unescapeName validName state index values final :
  lookup p name=Some(exactScanString closeName hasName unescapeName validName) ->
  StrCloseContract p stringCloseClasses closeName -> HasEscapeContract p escapeClasses hasName ->
  UnescapeContract p asciiClasses unescapeName -> Utf8ValidContract p asciiClasses validName ->
  Z.of_nat(List.length(bytes(heap state)243))+4<wordModulus ->
  invoke p(exec p fuel)name[index]state=Ok(values,final) ->
  values=[sourceScanString(heap state)index] /\ final=state.
Proof.
  intros Name Close Has Unescape Valid Size Run.
  destruct(scan_string_invoke p fuel name stringCloseClasses escapeClasses asciiClasses closeName hasName unescapeName validName
    state index values final Name Close Has Unescape Valid Run)as[value[Values[Same Model]]].
  rewrite Values,(scan_string_source_model fuel(heap state)index value Size Model);auto.
Qed.
Print Assumptions scan_string_source_invoke.
End AguaLFrontSourceScanString.
