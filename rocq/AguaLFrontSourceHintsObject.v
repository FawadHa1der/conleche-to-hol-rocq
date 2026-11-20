(** Physical regular-hints object parsing agrees with the source key,
    colon and numeric-tail observations, retaining each zero sentinel. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHasEscapeSlice
 AguaLFrontQuotedNatCode AguaLFrontSourceQuotedNatGuard AguaLFrontKeyWords AguaLFrontKeyOracle AguaLFrontKeyEndCode
 AguaLFrontSourceKeyEnd AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontSourceKeyInput
 AguaLFrontSourceKeyExecution AguaLFrontValueAtCode AguaLFrontSourceValueAt AguaLFrontSourceMemberQuote
 AguaLFrontHintsNumCode AguaLFrontHintsObjCode AguaLFrontSourceHintsNumber ScanTypes ScanCursor ScanCursorKey ScanFastKey ScanCursorValue.
Import ScanTypes.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHasEscapeSlice
 AguaLFrontQuotedNatCode AguaLFrontSourceQuotedNatGuard AguaLFrontKeyWords AguaLFrontKeyOracle AguaLFrontKeyEndCode
 AguaLFrontSourceKeyEnd AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontSourceKeyInput
 AguaLFrontSourceKeyExecution AguaLFrontValueAtCode AguaLFrontSourceValueAt AguaLFrontSourceMemberQuote
 AguaLFrontHintsNumCode AguaLFrontHintsObjCode AguaLFrontSourceHintsNumber.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceHintsObject.
Definition hintsObject b i:=if Nat.eqb(ScanCursor.byteAt b i)34 then
 let ending:=ScanCursorKey.keyEnd b(i+1)in if Nat.eqb ending 0 then O else
 match ScanFastKey.keyAt b i(ending-(i+1))with
 |kRegular=>let value:=ScanCursorValue.valueAt b i ending in
 if Nat.eqb value i then O else hintsNumber b value
 |_=>O end else O.
Lemma hints_regular_key key:eqb(W(Z.of_nat(keyCode key)))(W 51)=
 match key with kRegular=>true|_=>false end.
Proof. destruct key;reflexivity. Qed.
Local Opaque word byte U W B UB add sub eqb hintsNumValue.
Theorem hints_obj_source m index:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->
 hintsObjValue m index=W(Z.of_nat(hintsObject(frontInput m)(Z.to_nat(U index)))).
Proof.
 intro Size;unfold hintsObjValue,hintsObject;rewrite quote_at_source by exact Size.
 destruct(Nat.eqb(ScanCursor.byteAt(frontInput m)(Z.to_nat(U index)))34)eqn:Quote;[|reflexivity].
 set(input:=frontInput m);set(i:=Z.to_nat(U index)).
 assert(Length:List.length input=List.length(bytes m 243))by(unfold input,frontInput;apply length_map).
 assert(IndexId:Z.of_nat i=U index)by(unfold i;rewrite Z2Nat.id by apply(U_range _);reflexivity).
 assert(Inside:(i<List.length input)%nat).
 { destruct(lt_dec i(List.length input));[assumption|].
   unfold ScanCursor.byteAt in Quote;fold input i in Quote;rewrite nth_overflow in Quote by lia;discriminate. }
 assert(Start:U(add index(W 1))=U index+1).
 { rewrite add_unsigned;change(U(W 1))with 1;rewrite Z.mod_small;pose proof(U_range index);lia. }
 assert(StartNat:Z.to_nat(U(add index(W 1)))=(i+1)%nat).
 { rewrite Start,Z2Nat.inj_add by(pose proof(U_range index);lia);reflexivity. }
 rewrite key_end_source by exact Size;rewrite StartNat;fold input i.
 set(ending:=ScanCursorKey.keyEnd input(i+1));destruct(Nat.eqb ending 0)eqn:Zero.
 - apply Nat.eqb_eq in Zero;rewrite Zero;cbn[Z.of_nat];rewrite X64Words.eqb_refl;reflexivity.
 - apply Nat.eqb_neq in Zero;destruct(ScanCursorKey.keyEnd_bounds input(i+1)Zero)as[Low High];fold ending in Low,High.
   assert(EndRange:0<=Z.of_nat ending<wordModulus)by lia.
   rewrite(word_eq_natural(W(Z.of_nat ending))0)by(unfold wordModulus;lia).
   rewrite word_natural_constant by exact EndRange;rewrite Nat2Z.id;change(Z.to_nat 0)with O.
   rewrite(proj2(Nat.eqb_neq ending 0)Zero);cbn zeta.
   assert(Count:U(sub(W(Z.of_nat ending))(add index(W 1)))=Z.of_nat(ending-(i+1))).
   { rewrite sub_unsigned,word_constant_value by exact EndRange;rewrite Start,Z.mod_small by lia.
     rewrite Nat2Z.inj_sub by lia;lia. }
   rewrite(key_at_source frontKeyGroups m index(sub(W(Z.of_nat ending))(add index(W 1)))eq_refl).
   2:{ rewrite Count,Nat2Z.id;fold input i;lia. }
   2:{ unfold frontInput;rewrite length_map;exact Size. }
   rewrite Count,Nat2Z.id;fold input i;rewrite hints_regular_key.
   destruct(ScanFastKey.keyAt input i(ending-(i+1)));cbn[negb];try reflexivity.
   rewrite value_at_source by(rewrite ?word_constant_value by exact EndRange;lia).
   rewrite word_natural_constant by exact EndRange;rewrite Nat2Z.id;fold input i.
   set(value:=ScanCursorValue.valueAt input i ending).
   assert(ValueBound:(value<=List.length input)%nat).
   { destruct(Nat.eq_dec value i)as[Same|Different];[lia|].
     destruct(ScanCursorValue.bounds input i ending ltac:(lia)High Different);lia. }
   rewrite word_eq_ids,word_natural_constant by lia;rewrite Nat2Z.id;fold i.
   destruct(Nat.eqb value i);[reflexivity|].
   rewrite hints_num_source by exact Size;rewrite word_natural_constant by lia;rewrite Nat2Z.id;reflexivity.
Qed.
End AguaLFrontSourceHintsObject.
Print Assumptions AguaLFrontSourceHintsObject.hints_obj_source.
