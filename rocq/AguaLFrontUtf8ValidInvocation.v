(** Constructed finite invocation of the actual UTF-8 validator and its
    actual character decoder, including malformed-input rejection. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontUtf8CharCode AguaLFrontUtf8ValidCode
 AguaLFrontUtf8ValidTail AguaLFrontUtf8ValidExecution AguaLFrontUtf8ValidLoopComplete AguaLFrontUtf8ValidValue.
Import ListNotations X64Words AguaL AguaLFrontUtf8CharCode AguaLFrontUtf8ValidCode
 AguaLFrontUtf8ValidTail AguaLFrontUtf8ValidExecution AguaLFrontUtf8ValidLoopComplete AguaLFrontUtf8ValidValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8ValidInvocation.
Local Opaque word byte U W utf8ValidModel.
Theorem utf8_valid_exists p fuel classes name charName s index ending:
 lookup p name=Some(exactUtf8Valid classes charName) ->lookup p charName=Some exactUtf8Char ->
 U ending<=Z.of_nat(List.length(bytes(heap s)243)) -> U ending+4<wordModulus ->
 (Z.to_nat(U ending-U index)+1<fuel)%nat ->
 exists values final,invoke p(exec p fuel)name[index;ending]s=Ok(values,final).
Proof.
 intros Name Char Bound Room Enough;destruct fuel as[|fuel];[lia|].
 destruct(utf8_valid_body_exists p classes charName fuel(State(heap s)(localsInit[index;ending]))
  Char Bound Room Enough)as[q[t Body]].
 unfold invoke;rewrite Name.
 change(exists values final,bind(step p(exec p fuel)(utf8ValidBody classes charName)(State(heap s)(localsInit[index;ending])))
  (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=Ok(values,final)).
 rewrite Body;cbn[bind];eauto.
Qed.
Lemma utf8_valid_budget m index ending:
 U ending<=Z.of_nat(List.length(bytes m 243)) ->
 (Z.to_nat(U ending-U index)+1<2+List.length(bytes m 243))%nat.
Proof.
 intro Bound;pose proof(U_range index).
 destruct(Z_le_gt_dec(U ending-U index)0)as[Nonpositive|Positive].
 - destruct(U ending-U index);cbn;lia.
 - assert(Z.of_nat(Z.to_nat(U ending-U index))=U ending-U index)by(rewrite Z2Nat.id;lia);lia.
Qed.
Theorem utf8_valid_value_model p classes name charName s index ending:
 lookup p name=Some(exactUtf8Valid classes charName) ->lookup p charName=Some exactUtf8Char ->
 U ending<=Z.of_nat(List.length(bytes(heap s)243)) -> U ending+4<wordModulus ->
 utf8ValidModel(2+List.length(bytes(heap s)243))(heap s)classes index ending=
 Some(utf8ValidValue(heap s)classes index ending).
Proof.
 intros Name Char Bound Room.
 destruct(utf8_valid_exists p(2+List.length(bytes(heap s)243))classes name charName s index ending
  Name Char Bound Room(utf8_valid_budget(heap s)index ending Bound))as[values[final Run]].
 destruct(utf8_valid_invoke p(2+List.length(bytes(heap s)243))classes name charName s index ending values final
  Name(utf8_char_contract p charName Char)Run)as[value[Values[Final Model]]].
 unfold utf8ValidValue;rewrite Model;reflexivity.
Qed.
Theorem utf8_valid_complete p fuel classes name charName s index ending:
 lookup p name=Some(exactUtf8Valid classes charName) ->lookup p charName=Some exactUtf8Char ->
 U ending<=Z.of_nat(List.length(bytes(heap s)243)) -> U ending+4<wordModulus ->
 (Z.to_nat(U ending-U index)+1<fuel)%nat ->
 invoke p(exec p fuel)name[index;ending]s=Ok([utf8ValidValue(heap s)classes index ending],s).
Proof.
 intros Name Char Bound Room Enough.
 destruct(utf8_valid_exists p fuel classes name charName s index ending Name Char Bound Room Enough)as[values[final Run]].
 destruct(utf8_valid_invoke p fuel classes name charName s index ending values final
  Name(utf8_char_contract p charName Char)Run)as[value[Values[Final Model]]].
 pose proof(utf8_valid_value_model p classes name charName s index ending Name Char Bound Room)as Canonical.
 pose proof(utf8_valid_model_unique fuel(2+List.length(bytes(heap s)243))(heap s)classes index ending
  value(utf8ValidValue(heap s)classes index ending)Model Canonical)as Value;subst;exact Run.
Qed.
Theorem utf8_valid_finite p classes name charName s index ending:
 lookup p name=Some(exactUtf8Valid classes charName) ->lookup p charName=Some exactUtf8Char ->
 U ending<=Z.of_nat(List.length(bytes(heap s)243)) -> U ending+4<wordModulus ->
 invoke p(exec p(2+List.length(bytes(heap s)243)))name[index;ending]s=
 Ok([utf8ValidValue(heap s)classes index ending],s).
Proof.
 intros Name Char Bound Room;apply utf8_valid_complete with(charName:=charName);try assumption.
 apply utf8_valid_budget;exact Bound.
Qed.
End AguaLFrontUtf8ValidInvocation.
Print Assumptions AguaLFrontUtf8ValidInvocation.utf8_valid_finite.
