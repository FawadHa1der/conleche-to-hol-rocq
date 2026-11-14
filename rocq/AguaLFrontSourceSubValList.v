(** List-field dispatch returns the exact source endpoint. Counts and parsed
    natural values are irrelevant to this particular field's validation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontNatListCode AguaLFrontNatListTotal AguaLFrontSubValCode AguaLFrontSubValList
 AguaLFrontSourceNatListModel AguaLFrontSourceNatListResult ScanCursorResult ScanCursorNatList.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontNatListCode AguaLFrontNatListTotal AguaLFrontSubValCode AguaLFrontSubValList
 AguaLFrontSourceNatListModel AguaLFrontSourceNatListResult ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceSubValList.
Definition sourceListEnd b i:=match ScanCursorNatList.scanNatList b i with
 |Success _ endpoint=>W(Z.of_nat endpoint)|Failure _ _=>W 0 end.
Theorem sub_val_list_source p fuel name binderName boolName listName stringName slotName numName digitsName
 s position value values final:
 lookup p name=Some(exactSubVal binderName boolName listName stringName slotName) ->
 lookup p listName=Some(exactNatList numName) ->lookup p numName=Some(exactNumEnd digitsName) ->
 lookup p digitsName=Some(exactSkip decimalClasses) ->Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke p(exec p fuel)name[position;W 64;value]s=Ok(values,final) ->
 values=[sourceListEnd(frontInput(heap s))(Z.to_nat(U value))] /\ final=s.
Proof.
 intros Name List Number Digits Size Run;
 destruct(sub_val_list_invoke p fuel name binderName boolName listName stringName slotName numName digitsName
 s position value values final Name List Number Digits Size Run)as[Values Same].
 rewrite nat_list_source in Values by exact Size;unfold sourceListEnd.
 destruct(ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U value)));
 cbn[sourceListWords encodeListWords map hd]in Values;auto.
Qed.
End AguaLFrontSourceSubValList.
Print Assumptions AguaLFrontSourceSubValList.sub_val_list_source.
