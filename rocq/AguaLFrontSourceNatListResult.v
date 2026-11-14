(** Actual emitted list scanner returns exactly the direct source endpoint
    and element count, including every rejection case and arbitrary word cursor. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontNatListCode AguaLFrontNatListTotal AguaLFrontNatListResult AguaLFrontSourceBool
 AguaLFrontSourceNatListModel AguaLFrontSourceNatListEntry ScanCursorNatList.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontNatListCode AguaLFrontNatListTotal AguaLFrontNatListResult AguaLFrontSourceBool
 AguaLFrontSourceNatListModel AguaLFrontSourceNatListEntry.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceNatListResult.
Theorem nat_list_source m index:Z.of_nat(List.length(bytes m 243))<wordModulus ->
 natListValue m index=encodeListWords(sourceListWords(ScanCursorNatList.scanNatList(frontInput m)(Z.to_nat(U index)))).
Proof.
 intro Size;rewrite(index_word index)at 1;apply nat_list_source_value;[exact Size|pose proof(U_range index);lia].
Qed.
Theorem nat_list_source_invoke p fuel name numName digitsName s index values final:
 lookup p name=Some(exactNatList numName) ->lookup p numName=Some(exactNumEnd digitsName) ->
 lookup p digitsName=Some(exactSkip decimalClasses) ->Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke p(exec p fuel)name[index]s=Ok(values,final) ->
 values=encodeListWords(sourceListWords(ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U index)))) /\ final=s.
Proof.
 intros Name Number Digits Size Run;destruct(nat_list_result p fuel name numName digitsName s index values final
 Name Number Digits Size Run)as[Values Same];rewrite nat_list_source in Values by exact Size;auto.
Qed.
End AguaLFrontSourceNatListResult.
Print Assumptions AguaLFrontSourceNatListResult.nat_list_source_invoke.
