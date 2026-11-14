(** Every successful actual natural-list call returns the unique finite
    endpoint/count pair and preserves its entire caller state. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontNatListCode AguaLFrontNatListExecution AguaLFrontNatListTotal.
Import ListNotations X64Words AguaL AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontNatListCode AguaLFrontNatListExecution AguaLFrontNatListTotal.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatListResult.
Local Opaque word byte U W B UB add eqb.
Lemma nat_list_next_pair m index count want values:natListNext m index count want=NatListDone values ->
 exists ending amount,values=[ending;amount].
Proof.
 unfold natListNext,natListNumberNext;intro Next;
 repeat match type of Next with context[if ?test then _ else _]=>destruct test end;
 try discriminate;inversion Next;subst;unfold natListError;eauto.
Qed.
Lemma nat_list_fuel_pair fuel m index count want values:natListFuel fuel m index count want=Some values ->
 exists ending amount,values=[ending;amount].
Proof.
 revert index count want;induction fuel;intros index count want Run;[discriminate|].
 cbn[natListFuel]in Run;destruct(natListNext m index count want)eqn:Next.
 - inversion Run;subst;eapply nat_list_next_pair;exact Next.
 - eapply IHfuel;exact Run.
Qed.
Lemma nat_list_model_pair fuel m index values:natListModel fuel m index=Some values ->
 exists ending amount,values=[ending;amount].
Proof.
 unfold natListModel;destruct((U index<?U(len8 m 243))&&eqb(W(UB(getD(B 0)(bytes m 243)(U index))))(W 91)).
 - apply nat_list_fuel_pair.
 - intro Run;inversion Run;subst;unfold natListError;eauto.
Qed.
Theorem nat_list_value_pair m index:Z.of_nat(List.length(bytes m 243))<wordModulus ->
 exists ending amount,natListValue m index=[ending;amount].
Proof. intro Size;eapply nat_list_model_pair;apply nat_list_value;exact Size. Qed.
Theorem nat_list_result p fuel name numName digitsName s index values final:
 lookup p name=Some(exactNatList numName) ->lookup p numName=Some(exactNumEnd digitsName) ->
 lookup p digitsName=Some(exactSkip decimalClasses) ->Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke p(exec p fuel)name[index]s=Ok(values,final) ->values=natListValue(heap s)index /\ final=s.
Proof.
 intros Name Number Digits Size Run;destruct(nat_list_invoke p fuel name numName digitsName s index values final
 Name Number Digits Run)as[Result Same];split;[eapply nat_list_model_value;[exact Size|exact Result]|exact Same].
Qed.
End AguaLFrontNatListResult.
Print Assumptions AguaLFrontNatListResult.nat_list_result.
