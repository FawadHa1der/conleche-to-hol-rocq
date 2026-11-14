(** The actual natural-list validator returns its canonical endpoint/count
    pair at an explicit input-sized fuel, with no successful-call premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNatListCode
 AguaLFrontNatListTotal AguaLFrontNatListResult AguaLFrontNatListEntryComplete.
Import ListNotations X64Words AguaL AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNatListCode
 AguaLFrontNatListTotal AguaLFrontNatListResult AguaLFrontNatListEntryComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatListInvocationComplete.
Local Opaque word byte U W B UB add eqb.
Theorem nat_list_exists p fuel name numName digitsName s index:
 lookup p name=Some(exactNatList numName) ->lookup p numName=Some(exactNumEnd digitsName) ->
 lookup p digitsName=Some(exactSkip decimalClasses) ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 (List.length(bytes(heap s)243)+2<fuel)%nat ->
 exists values final,invoke p(exec p fuel)name[index]s=Ok(values,final).
Proof.
 intros Name Number Digits Size Enough;destruct fuel as[|fuel];[lia|].
 destruct(nat_list_entry_complete p fuel numName digitsName(State(heap s)(localsInit[index]))Number Digits Size Enough)
 as[q[t Body]].
 unfold invoke;rewrite Name.
 change(exists values final,bind(step p(exec p fuel)(natListBodyEntry numName)(State(heap s)(localsInit[index])))
  (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=Ok(values,final)).
 rewrite Body;cbn[bind];eauto.
Qed.
Theorem nat_list_complete p fuel name numName digitsName s index:
 lookup p name=Some(exactNatList numName) ->lookup p numName=Some(exactNumEnd digitsName) ->
 lookup p digitsName=Some(exactSkip decimalClasses) ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 (List.length(bytes(heap s)243)+2<fuel)%nat ->
 invoke p(exec p fuel)name[index]s=Ok(natListValue(heap s)index,s).
Proof.
 intros Name Number Digits Size Enough.
 destruct(nat_list_exists p fuel name numName digitsName s index Name Number Digits Size Enough)as[values[final Run]].
 destruct(nat_list_result p fuel name numName digitsName s index values final Name Number Digits Size Run)as[Values Final];subst;exact Run.
Qed.
Theorem nat_list_finite p name numName digitsName s index:
 lookup p name=Some(exactNatList numName) ->lookup p numName=Some(exactNumEnd digitsName) ->
 lookup p digitsName=Some(exactSkip decimalClasses) ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke p(exec p(3+List.length(bytes(heap s)243))%nat)name[index]s=Ok(natListValue(heap s)index,s).
Proof. intros Name Number Digits Size;apply nat_list_complete with(numName:=numName)(digitsName:=digitsName);try assumption;lia. Qed.
End AguaLFrontNatListInvocationComplete.
Print Assumptions AguaLFrontNatListInvocationComplete.nat_list_finite.
