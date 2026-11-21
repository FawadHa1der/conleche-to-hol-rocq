(** Exact consecutive DIND writes and their full physical contents. The slice
    stays inside an allocated record, with no wrapped field addresses. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveWorkBlock
 AguaLFrontInductivePermanentOwnership.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInductiveWorkBlock
 AguaLFrontInductivePermanentOwnership.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductivePermanentWords.
Definition permanentAddress base (offset:nat):=match offset with
 |O=>base|Datatypes.S _=>add base(W(Z.of_nat offset))end.
Fixpoint permanentWords m base first (values:list word):=match values with
 |[]=>m|value::rest=>permanentWords(set64 m(tier0 68)(permanentAddress base first)value)base(Datatypes.S first)rest end.
Local Opaque U W add.
Lemma permanent_address_add base offset:permanentAddress base offset=add base(W(Z.of_nat offset)).
Proof. destruct offset;[symmetry;apply add_zero|reflexivity]. Qed.
Lemma permanent_offset_unsigned size offset:Z.of_nat offset<U size->U(W(Z.of_nat offset))=Z.of_nat offset.
Proof. intro Fit;rewrite U_W;apply Z.mod_small;pose proof(U_range size);lia. Qed.
Theorem permanent_words_preserved values m base size first:
 PermanentOwned m base size->Z.of_nat first+Z.of_nat(List.length values)<=U size->
 PermanentPreserved m(permanentWords m base first values)base size.
Proof.
 revert m first;induction values as[|value rest IH];intros m first Owned Fit.
 - apply permanent_preserved_refl;exact Owned.
 - cbn[List.length]in Fit;rewrite Nat2Z.inj_succ in Fit.
   assert(Offset:U(W(Z.of_nat first))<U size)by(rewrite permanent_offset_unsigned with(size:=size) by lia;lia).
   pose proof(proj1(permanent_field_preserved m base size(W(Z.of_nat first))value Owned Offset))as Write.
   cbn[permanentWords];rewrite permanent_address_add.
   eapply permanent_preserved_trans;[exact Write|apply IH;[exact(permanent_preserved_owned _ _ _ _ Write)|rewrite Nat2Z.inj_succ;lia]].
Qed.
Theorem permanent_words_outside values m base size first other:
 PermanentOwned m base size->Z.of_nat first+Z.of_nat(List.length values)<=U size->
 Z.of_nat other<U size->(other<first\/first+List.length values<=other)%nat->
 readWord(permanentWords m base first values)(tier0 68)(permanentAddress base other)=readWord m(tier0 68)(permanentAddress base other).
Proof.
 revert m first;induction values as[|value rest IH];intros m first Owned Fit Other Outside;[reflexivity|].
 cbn[List.length]in Fit,Outside;rewrite Nat2Z.inj_succ in Fit.
 assert(Offset:U(W(Z.of_nat first))<U size)by(rewrite permanent_offset_unsigned with(size:=size) by lia;lia).
 destruct(permanent_field_preserved m base size(W(Z.of_nat first))value Owned Offset)as[Write[Here OtherFields]].
 cbn[permanentWords];rewrite permanent_address_add at 1.
 rewrite IH;try(exact(permanent_preserved_owned _ _ _ _ Write));try exact Other;try(rewrite Nat2Z.inj_succ;lia);try lia.
 rewrite permanent_address_add;apply OtherFields.
 - rewrite permanent_offset_unsigned with(size:=size) by exact Other;exact Other.
 - intro Same;apply(f_equal U)in Same;rewrite !permanent_offset_unsigned with(size:=size) in Same by lia;lia.
Qed.
Theorem permanent_words_value values m base size first index value:
 PermanentOwned m base size->Z.of_nat first+Z.of_nat(List.length values)<=U size->
 nth_error values index=Some value->
 readWord(permanentWords m base first values)(tier0 68)(permanentAddress base(first+index))=value.
Proof.
 revert m first index;induction values as[|head rest IH];intros m first index Owned Fit Read;[destruct index;discriminate|].
 cbn[List.length]in Fit;rewrite Nat2Z.inj_succ in Fit.
 assert(Offset:U(W(Z.of_nat first))<U size)by(rewrite permanent_offset_unsigned with(size:=size) by lia;lia).
 destruct(permanent_field_preserved m base size(W(Z.of_nat first))head Owned Offset)as[Write[Here OtherFields]].
 cbn[permanentWords];rewrite permanent_address_add at 1.
 destruct index as[|index].
 - injection Read as <-;rewrite Nat.add_0_r.
   rewrite permanent_words_outside with(size:=size);try(exact(permanent_preserved_owned _ _ _ _ Write));try(rewrite Nat2Z.inj_succ;lia);try lia.
   rewrite permanent_address_add;exact Here.
 - replace(first+Datatypes.S index)%nat with(Datatypes.S first+index)%nat by lia.
   apply IH;[exact(permanent_preserved_owned _ _ _ _ Write)|rewrite Nat2Z.inj_succ;lia|exact Read].
Qed.
End AguaLFrontInductivePermanentWords.
Print Assumptions AguaLFrontInductivePermanentWords.permanent_words_value.
