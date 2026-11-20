(** Computed declaration reader outputs, using the actual slot, boolean and
    natural-list models. There is no supplied reader result. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclCode AguaLFrontDeclRead AguaLFrontDeclFields AguaLFrontDeclProgress
 AguaLFrontSlotNatCode AguaLFrontBoolCode AguaLFrontNatListTotal AguaLFrontNatListResult.
Import ListNotations X64Words AguaL AguaLFrontDeclCode AguaLFrontDeclRead AguaLFrontDeclFields AguaLFrontDeclProgress
 AguaLFrontSlotNatCode AguaLFrontBoolCode AguaLFrontNatListTotal AguaLFrontNatListResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclPrimitive.
Definition primitiveDeclRead r m position start:=match r with
 |SlotReader _=>Readout(slotNatValue m position start)(W 0)(W 0)
 |BoolReader _=>Readout(nth 2(boolValue m start)(W 0))(nth 0(boolValue m start)(W 0))(nth 1(boolValue m start)(W 0))
 |ListReader _=>Readout(nth 0(natListValue m start)(W 0))(W 0)(nth 1(natListValue m start)(W 0))
 |EndReader _=>Readout(W 0)(W 0)(W 0)end.
Definition PrimitiveFields fields:=forall f,In f fields->
 declReader f=SlotReader "slot_nat" \/declReader f=BoolReader "scan_bool" \/declReader f=ListReader "scan_nat_list".
Local Opaque word U W eqb.
Theorem primitive_slot_progress fields m:DeclSlotProgress primitiveDeclRead fields m.
Proof.
 intros f position start Member Kind Nonzero;destruct(declReader f);try discriminate.
 cbn[primitiveDeclRead readEnd]in *;unfold slotNatValue in *.
 destruct(U(AguaLFrontNumEndCode.AguaLFrontNumEndCode.numEndValue m start)=?U start);[rewrite eqb_refl in Nonzero;discriminate|].
 destruct(U position<?U(AguaLFrontNumEndCode.AguaLFrontNumEndCode.numEndValue m start))eqn:Progress.
 - apply Z.ltb_lt;exact Progress.
 - rewrite eqb_refl in Nonzero;discriminate.
Qed.
Lemma primitive_bool_values name m position start:
 declReadValues(BoolReader name)(primitiveDeclRead(BoolReader name)m position start)=boolValue m start.
Proof.
 unfold primitiveDeclRead,boolValue;repeat match goal with|-context[if ?test then _ else _]=>destruct test end;reflexivity.
Qed.
Lemma primitive_list_values name m position start:
 Z.of_nat(List.length(bytes m 243))<wordModulus->
 declReadValues(ListReader name)(primitiveDeclRead(ListReader name)m position start)=natListValue m start.
Proof.
 intro Size;unfold primitiveDeclRead;destruct(nat_list_value_pair m start Size)as[ending[amount Pair]];rewrite Pair;reflexivity.
Qed.
End AguaLFrontDeclPrimitive.
Print Assumptions AguaLFrontDeclPrimitive.primitive_slot_progress.
