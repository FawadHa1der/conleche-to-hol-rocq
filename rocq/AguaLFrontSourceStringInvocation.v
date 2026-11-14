(** Complete pinned-shape scan_string invocation: all parsing/validation
    helpers execute, and the result is the exact source acceptance cursor. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode AguaLFrontUNextCode
 AguaLFrontUtf8CharCode AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidTail AguaLFrontEscapeLoopCode
 AguaLFrontHasEscapeCode AguaLFrontStrCloseCode AguaLFrontUnescapeCode AguaLFrontUnescapeContracts
 AguaLFrontScanStringCode AguaLFrontScanStringContracts AguaLFrontSourceScanStringReadout AguaLFrontSourceScanString
 AguaLFrontSourceStringBodyComplete.
Import ListNotations X64Words AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode AguaLFrontUNextCode
 AguaLFrontUtf8CharCode AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidTail AguaLFrontEscapeLoopCode
 AguaLFrontHasEscapeCode AguaLFrontStrCloseCode AguaLFrontUnescapeCode AguaLFrontUnescapeContracts
 AguaLFrontScanStringCode AguaLFrontScanStringContracts AguaLFrontSourceScanStringReadout AguaLFrontSourceScanString
 AguaLFrontSourceStringBodyComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceStringInvocation.
Local Opaque word byte U W.
Theorem scan_string_exists p fuel name closeName hasName unescapeName validName charName byteName valueName hexName threeName nextName s index:
 lookup p name=Some(exactScanString closeName hasName unescapeName validName) ->
 lookup p closeName=Some(exactStrClose stringCloseClasses) ->lookup p hasName=Some(exactHasEscape escapeClasses) ->
 lookup p unescapeName=Some(exactUnescape validName byteName hexName nextName) ->
 lookup p validName=Some(exactUtf8Valid asciiClasses charName) ->lookup p charName=Some exactUtf8Char ->
 lookup p byteName=Some exactFrontByteIn ->lookup p valueName=Some exactFrontHexValue ->
 lookup p hexName=Some(exactFrontHex4 byteName valueName) ->lookup p threeName=Some(exactFrontHex3 byteName valueName) ->
 lookup p nextName=Some(exactUNext byteName threeName) ->
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus ->(2*List.length(bytes(heap s)243)+5<fuel)%nat ->
 exists values final,invoke p(exec p fuel)name[index]s=Ok(values,final).
Proof.
 intros Name Close Has Escape Valid Char Bytes Hex Four Three Next Size Enough;destruct fuel as[|fuel];[lia|].
 destruct(scan_string_body_exists p fuel closeName hasName unescapeName validName charName byteName valueName hexName threeName nextName
  (State(heap s)(localsInit[index]))Close Has Escape Valid Char Bytes Hex Four Three Next Size ltac:(cbn[heap];lia))as[q[t Body]].
 unfold invoke;rewrite Name.
 change(exists values final,bind(step p(exec p fuel)(scanStringBody closeName hasName unescapeName validName)
  (State(heap s)(localsInit[index])))
 (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=Ok(values,final)).
 rewrite Body;cbn[bind];eauto.
Qed.
Theorem scan_string_source_complete p fuel name closeName hasName unescapeName validName charName byteName valueName hexName threeName nextName s index:
 lookup p name=Some(exactScanString closeName hasName unescapeName validName) ->
 lookup p closeName=Some(exactStrClose stringCloseClasses) ->lookup p hasName=Some(exactHasEscape escapeClasses) ->
 lookup p unescapeName=Some(exactUnescape validName byteName hexName nextName) ->
 lookup p validName=Some(exactUtf8Valid asciiClasses charName) ->lookup p charName=Some exactUtf8Char ->
 lookup p byteName=Some exactFrontByteIn ->lookup p valueName=Some exactFrontHexValue ->
 lookup p hexName=Some(exactFrontHex4 byteName valueName) ->lookup p threeName=Some(exactFrontHex3 byteName valueName) ->
 lookup p nextName=Some(exactUNext byteName threeName) ->
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus ->(2*List.length(bytes(heap s)243)+5<fuel)%nat ->
 invoke p(exec p fuel)name[index]s=Ok([sourceScanString(heap s)index],s).
Proof.
 intros Name Close Has Escape Valid Char Bytes Hex Four Three Next Size Enough.
 pose proof(utf8_valid_contract p asciiClasses validName charName Valid(utf8_char_contract p charName Char))as ValidContract.
 pose proof(u_next_contract p nextName byteName valueName threeName Next Bytes Hex Three)as NextContract.
 pose proof(unescape_contract p asciiClasses unescapeName validName byteName valueName hexName nextName
  Escape ValidContract Bytes Hex Four NextContract)as EscapeContract.
 destruct(scan_string_exists p fuel name closeName hasName unescapeName validName charName byteName valueName hexName threeName nextName
  s index Name Close Has Escape Valid Char Bytes Hex Four Three Next Size Enough)as[values[final Run]].
 destruct(scan_string_source_invoke p fuel name closeName hasName unescapeName validName s index values final Name
  (str_close_contract p stringCloseClasses closeName Close)(has_escape_contract p escapeClasses hasName Has)
  EscapeContract ValidContract Size Run)as[Values Final];subst;exact Run.
Qed.
Theorem scan_string_source_finite p name closeName hasName unescapeName validName charName byteName valueName hexName threeName nextName s index:
 lookup p name=Some(exactScanString closeName hasName unescapeName validName) ->
 lookup p closeName=Some(exactStrClose stringCloseClasses) ->lookup p hasName=Some(exactHasEscape escapeClasses) ->
 lookup p unescapeName=Some(exactUnescape validName byteName hexName nextName) ->
 lookup p validName=Some(exactUtf8Valid asciiClasses charName) ->lookup p charName=Some exactUtf8Char ->
 lookup p byteName=Some exactFrontByteIn ->lookup p valueName=Some exactFrontHexValue ->
 lookup p hexName=Some(exactFrontHex4 byteName valueName) ->lookup p threeName=Some(exactFrontHex3 byteName valueName) ->
 lookup p nextName=Some(exactUNext byteName threeName) ->
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus ->
 invoke p(exec p(6+2*List.length(bytes(heap s)243)))name[index]s=Ok([sourceScanString(heap s)index],s).
Proof.
 intros Name Close Has Escape Valid Char Bytes Hex Four Three Next Size.
 apply(scan_string_source_complete p _ name closeName hasName unescapeName validName charName byteName valueName hexName threeName nextName);
 try assumption;lia.
Qed.
End AguaLFrontSourceStringInvocation.
Print Assumptions AguaLFrontSourceStringInvocation.scan_string_source_finite.
