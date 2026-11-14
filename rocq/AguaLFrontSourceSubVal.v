(** Complete actual sub_val dispatch, joining all five independently proved
    readers. The extra UTF-8 lookahead room is needed only for string fields. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontMatchCode
 AguaLFrontBinderCode AguaLFrontBoolCode AguaLFrontNatListCode AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontSlotNatCode AguaLFrontStrCloseCode AguaLFrontEscapeLoopCode AguaLFrontUtf8ValidCode
 AguaLFrontUnescapeContracts AguaLFrontScanStringCode AguaLFrontScanStringContracts AguaLFrontSubValCode
 AguaLFrontSourceSubValBinder AguaLFrontSourceSubValBool AguaLFrontSourceSubValList AguaLFrontSourceSubValString
 AguaLFrontSourceSubValNumeric AguaLFrontSourceSlotNat AguaLFrontSourceScanStringReadout ScanCursorBinderInfo.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontMatchCode
 AguaLFrontBinderCode AguaLFrontBoolCode AguaLFrontNatListCode AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontSlotNatCode AguaLFrontStrCloseCode AguaLFrontEscapeLoopCode AguaLFrontUtf8ValidCode
 AguaLFrontUnescapeContracts AguaLFrontScanStringCode AguaLFrontScanStringContracts AguaLFrontSubValCode
 AguaLFrontSourceSubValBinder AguaLFrontSourceSubValBool AguaLFrontSourceSubValList AguaLFrontSourceSubValString
 AguaLFrontSourceSubValNumeric AguaLFrontSourceSlotNat AguaLFrontSourceScanStringReadout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceSubVal.
Definition subValSource m position key value:=
 if eqb key(W 5)then W(Z.of_nat(ScanCursorBinderInfo.scanBinderInfo(frontInput m)(Z.to_nat(U value))))else
 if eqb key(W 37)then boolSourceEnd(frontInput m)(Z.to_nat(U value))else
 if eqb key(W 64)then sourceListEnd(frontInput m)(Z.to_nat(U value))else
 if eqb key(W 56)then sourceScanString m value else
 W(Z.of_nat(numberSlot(frontInput m)(Z.to_nat(U position))(Z.to_nat(U value)))).
Theorem sub_val_source p fuel name binderName boolName listName stringName slotName
 wordName litName numName digitsName closeName hasName unescapeName validName s position key value values final:
 lookup p name=Some(exactSubVal binderName boolName listName stringName slotName) ->
 lookup p binderName=Some(exactBinder wordName) ->lookup p wordName=Some(exactMatch wordLiteralBytes) ->
 lookup p boolName=Some(exactBool litName) ->lookup p litName=Some(exactMatch boolLiteralBytes) ->
 lookup p listName=Some(exactNatList numName) ->lookup p slotName=Some(exactSlotNat numName) ->
 lookup p numName=Some(exactNumEnd digitsName) ->lookup p digitsName=Some(exactSkip decimalClasses) ->
 lookup p stringName=Some(exactScanString closeName hasName unescapeName validName) ->
 StrCloseContract p stringCloseClasses closeName ->HasEscapeContract p escapeClasses hasName ->
 UnescapeContract p asciiClasses unescapeName ->Utf8ValidContract p asciiClasses validName ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 (key=W 56 ->Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus) ->
 invoke p(exec p fuel)name[position;key;value]s=Ok(values,final) ->
 values=[subValSource(heap s)position key value] /\ final=s.
Proof.
 intros Name Binder Word Boolean Lit List Slot Number Digits String Close Has Unescape Valid Size Room Run.
 unfold subValSource;destruct(eqb key(W 5))eqn:B.
 - apply eqb_spec in B;subst key;eapply sub_val_binder_source;eassumption.
 - destruct(eqb key(W 37))eqn:T.
   + apply eqb_spec in T;subst key;eapply sub_val_bool_source;eassumption.
   + destruct(eqb key(W 64))eqn:L.
     * apply eqb_spec in L;subst key;eapply sub_val_list_source;eassumption.
     * destruct(eqb key(W 56))eqn:S.
       -- apply eqb_spec in S;subst key;eapply sub_val_string_source;try eassumption;apply Room;reflexivity.
       -- eapply sub_val_numeric_source;try eassumption;unfold ordinarySubKey;rewrite B,T,L,S;reflexivity.
Qed.
End AguaLFrontSourceSubVal.
Print Assumptions AguaLFrontSourceSubVal.sub_val_source.
