(** String-field dispatch inherits the exact source string acceptance
    result, with the actual UTF-8 lookahead size premise kept explicit. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontStrCloseCode AguaLFrontEscapeLoopCode AguaLFrontUtf8ValidCode
 AguaLFrontUnescapeContracts AguaLFrontScanStringCode AguaLFrontScanStringContracts
 AguaLFrontSubValCode AguaLFrontSubValString AguaLFrontSourceScanStringModel AguaLFrontSourceScanStringReadout.
Import ListNotations X64Words AguaL AguaLFrontStrCloseCode AguaLFrontEscapeLoopCode AguaLFrontUtf8ValidCode
 AguaLFrontUnescapeContracts AguaLFrontScanStringCode AguaLFrontScanStringContracts
 AguaLFrontSubValCode AguaLFrontSubValString AguaLFrontSourceScanStringModel AguaLFrontSourceScanStringReadout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceSubValString.
Theorem sub_val_string_source p fuel name binderName boolName listName stringName slotName
 closeName hasName unescapeName validName s position value values final :
 lookup p name=Some(exactSubVal binderName boolName listName stringName slotName) ->
 lookup p stringName=Some(exactScanString closeName hasName unescapeName validName) ->
 StrCloseContract p stringCloseClasses closeName -> HasEscapeContract p escapeClasses hasName ->
 UnescapeContract p asciiClasses unescapeName -> Utf8ValidContract p asciiClasses validName ->
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus ->
 invoke p(exec p fuel)name[position;W 56;value]s=Ok(values,final) ->
 values=[sourceScanString(heap s)value] /\ final=s.
Proof.
 intros Name String Close Has Unescape Valid Size Run.
 destruct(sub_val_string_invoke p fuel name binderName boolName listName stringName slotName
 stringCloseClasses escapeClasses asciiClasses closeName hasName unescapeName validName
 s position value values final Name String Close Has Unescape Valid Run)as[endpoint[Values[Same Model]]].
 rewrite(scan_string_source_model(Nat.pred fuel)(heap s)value endpoint Size Model)in Values;auto.
Qed.
End AguaLFrontSourceSubValString.
Print Assumptions AguaLFrontSourceSubValString.sub_val_string_source.
