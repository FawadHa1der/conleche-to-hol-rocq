(** The actual quoted-member value equals the natural source key/value prefix.
    Bounds of the terminator and colon scan discharge every word conversion. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontKeyWords AguaLFrontKeyEndCode AguaLFrontSourceKeyEnd AguaLFrontValueAtCode AguaLFrontSourceValueAt
 AguaLFrontKeyGroups AguaLFrontSourceKeyInput AguaLFrontSourceKeyExecution AguaLFrontMemberCode
 AguaLFrontSourceMemberModel ScanCursorKey ScanCursorValue.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyWords
 AguaLFrontKeyEndCode AguaLFrontSourceKeyEnd AguaLFrontValueAtCode AguaLFrontSourceValueAt
 AguaLFrontKeyGroups AguaLFrontSourceKeyInput AguaLFrontSourceKeyExecution AguaLFrontMemberCode AguaLFrontSourceMemberModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceMemberQuote.
Local Opaque word byte U W B UB add sub.
Lemma word_eq_ids a b : eqb a b=Nat.eqb(Z.to_nat(U a))(Z.to_nat(U b)).
Proof.
 unfold eqb;destruct(Z.eqb(U a)(U b))eqn:Eq,(Nat.eqb(Z.to_nat(U a))(Z.to_nat(U b)))eqn:Nat;try reflexivity;
 apply Z.eqb_eq in Eq||apply Z.eqb_neq in Eq;apply Nat.eqb_eq in Nat||apply Nat.eqb_neq in Nat;
 pose proof(U_range a);pose proof(U_range b);lia.
Qed.
Local Opaque eqb.
Lemma word_from_id a : W(Z.of_nat(Z.to_nat(U a)))=a.
Proof. rewrite Z2Nat.id by apply(U_range a);apply W_U. Qed.
Theorem member_quote_source m index want : Z.of_nat(List.length(bytes m 243))<wordModulus ->
 U index<Z.of_nat(List.length(bytes m 243)) ->
 memberQuoteValue m index want=encodeMember(sourceMemberQuote(frontInput m)(Z.to_nat(U index))(Z.to_nat(U want))).
Proof.
 intros Size Index;unfold memberQuoteValue,sourceMemberQuote.
 rewrite(word_eq_natural want 0)by(unfold wordModulus;lia).
 change(Z.to_nat 0)with 0%nat;destruct(Nat.eqb(Z.to_nat(U want))0);[reflexivity|].
 rewrite key_end_source by exact Size.
 assert(Start:U(add index(W 1))=U index+1).
 { rewrite add_unsigned,word_constant_value by(unfold wordModulus;lia).
   apply Z.mod_small;pose proof(U_range index);lia. }
 assert(StartNat:Z.to_nat(U(add index(W 1)))=(Z.to_nat(U index)+1)%nat).
 { rewrite Start,Z2Nat.inj_add by(pose proof(U_range index);lia);reflexivity. }
 rewrite StartNat.
 set(input:=frontInput m);set(i:=Z.to_nat(U index));set(ending:=ScanCursorKey.keyEnd input(i+1)).
 assert(Length:List.length input=List.length(bytes m 243))by(unfold input,frontInput;apply length_map).
 assert(IndexId:Z.of_nat i=U index)by(unfold i;rewrite Z2Nat.id by apply(U_range index);reflexivity).
 destruct(Nat.eqb ending 0)eqn:EndZero.
 - apply Nat.eqb_eq in EndZero;rewrite EndZero;cbn [Z.of_nat];rewrite eqb_refl;reflexivity.
 - apply Nat.eqb_neq in EndZero.
   destruct(ScanCursorKey.keyEnd_bounds input(i+1)EndZero)as[Low High];fold ending in Low,High.
   assert(EndRange:0<=Z.of_nat ending<wordModulus)by lia.
   rewrite(word_eq_natural(W(Z.of_nat ending))0)by(unfold wordModulus;lia).
   rewrite word_natural_constant by exact EndRange;rewrite Nat2Z.id.
   assert(EndTest:Nat.eqb ending 0=false)by(apply Nat.eqb_neq;exact EndZero).
   change(Z.to_nat 0)with 0%nat;rewrite EndTest;cbn zeta.
   rewrite value_at_source by(rewrite ?word_constant_value by exact EndRange;lia).
   rewrite word_natural_constant by exact EndRange;rewrite Nat2Z.id;fold input i.
   set(value:=ScanCursorValue.valueAt input i ending).
   assert(ValueBound:(value<=List.length input)%nat).
   { destruct(Nat.eq_dec value i)as[Same|Different];[lia|].
     destruct(ScanCursorValue.bounds input i ending ltac:(lia)High Different);lia. }
   rewrite word_eq_ids,word_natural_constant by lia;rewrite Nat2Z.id;fold i.
   destruct(Nat.eqb value i)eqn:Same;[reflexivity|].
   assert(Count:U(sub(W(Z.of_nat ending))(add index(W 1)))=Z.of_nat(ending-(i+1))).
   { rewrite sub_unsigned,word_constant_value by exact EndRange;rewrite Start,Z.mod_small by lia.
     rewrite Nat2Z.inj_sub by lia;lia. }
   rewrite(key_at_source frontKeyGroups m index(sub(W(Z.of_nat ending))(add index(W 1)))eq_refl).
   + rewrite Count,Nat2Z.id;fold input i;unfold encodeMember;cbn [map];rewrite !word_from_id,IndexId,W_U;reflexivity.
   + rewrite Count,Nat2Z.id;fold input i;lia.
   + unfold frontInput;rewrite length_map;exact Size.
Qed.
Print Assumptions member_quote_source.
End AguaLFrontSourceMemberQuote.
