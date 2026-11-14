(** Ordinary numeric object fields use the source number scanner, including
    its real key-position progress guard. The numeric/application/projection
    field tables select only this verified branch. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontSlotNatCode AguaLFrontSourceSlotNat AguaLFrontSubBitValue AguaLFrontSubValCode
 AguaLFrontSubValNumeric AguaLFrontKeyOracle ScanTypes.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontSlotNatCode AguaLFrontSourceSlotNat AguaLFrontSubBitValue AguaLFrontSubValCode
 AguaLFrontSubValNumeric AguaLFrontKeyOracle ScanTypes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceSubValNumeric.
Definition NumericKind kind := kind=kApp \/ kind=kNum \/ kind=kProj.
Lemma selected_numeric_key kind key : NumericKind kind ->
 subBitNatural(keyCode kind)(keyCode key)<>O -> ordinarySubKey(W(Z.of_nat(keyCode key)))=true.
Proof.
 intros Kind;destruct Kind as[Kind|[Kind|Kind]];subst kind;destruct key;
 cbn[subBitNatural bitValue keyCode];intro Selected;try contradiction;reflexivity.
Qed.
Theorem sub_val_numeric_source p fuel name binderName boolName listName stringName slotName numName digitsName
 s position key value values final :
 lookup p name=Some(exactSubVal binderName boolName listName stringName slotName) ->
 lookup p slotName=Some(exactSlotNat numName) ->lookup p numName=Some(exactNumEnd digitsName) ->
 lookup p digitsName=Some(exactSkip decimalClasses) ->ordinarySubKey key=true ->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus ->
 invoke p(exec p fuel)name[position;key;value]s=Ok(values,final) ->
 values=[W(Z.of_nat(numberSlot(frontInput(heap s))(Z.to_nat(U position))(Z.to_nat(U value))))] /\ final=s.
Proof.
 intros Lookup Slot Number Digits Ordinary Size Run.
 destruct(sub_val_numeric_invoke p fuel name binderName boolName listName stringName slotName numName digitsName
 s position key value values final Lookup Slot Number Digits Ordinary Run)as[Values Same].
 rewrite slot_nat_source in Values by exact Size;auto.
Qed.
End AguaLFrontSourceSubValNumeric.
Print Assumptions AguaLFrontSourceSubValNumeric.sub_val_numeric_source.
