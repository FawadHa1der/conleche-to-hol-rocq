(** The input to the actual map is a physical record-column of exact natural
    IDs. Scratch-list growth preserves that column and all earlier words. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment AguaLFrontInductiveIdsSegment.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment AguaLFrontInductiveIdsSegment.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveMapFields.
Definition MapFields m base stride offset(ids:list nat):=
 Forall(fun id=>Z.of_nat id<wordModulus)ids/\forall index id,nth_error ids index=Some id->
 readWord m(tier0 70)(add(add base(mul stride(W(Z.of_nat index))))offset)=W(Z.of_nat id).
Theorem map_fields_frame m final base stride offset ids:
 WordStoreFrame[71]%nat m final->MapFields m base stride offset ids->MapFields final base stride offset ids.
Proof.
 intros Frame[Bounds Fields];split;[exact Bounds|].
 intros index id Found;unfold readWord;rewrite(word_store_arrays _ _ _ Frame(tier0 70))by(simpl;intuition discriminate).
 exact(Fields index id Found).
Qed.
Lemma map_field_bound m base stride offset ids index id:MapFields m base stride offset ids->nth_error ids index=Some id->Z.of_nat id<wordModulus.
Proof. intros[Bounds Fields]Found;rewrite Forall_forall in Bounds;apply Bounds;eapply nth_error_In;exact Found. Qed.
Lemma segment_growth m final base prefix suffix:
 WorkSegment m 71 base prefix->WorkSegment final 71 base(prefix++suffix)->
 U(readWord m(tier0 71)(W 0))<=U(readWord final(tier0 71)(W 0)).
Proof. intros[_[Before _]][_[After _]];rewrite length_app,Nat2Z.inj_add in After;lia. Qed.
Lemma forall2_frame{A B}(first second:A->B->Prop)left right:
 (forall x y,first x y->second x y)->Forall2 first left right->Forall2 second left right.
Proof. intros Frame Both;induction Both;constructor;auto. Qed.
End AguaLFrontInductiveMapFields.
Print Assumptions AguaLFrontInductiveMapFields.map_fields_frame.
