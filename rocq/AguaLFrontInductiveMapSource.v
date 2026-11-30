(** Source lookup reconstruction and physical-vector projection for the
    actual map results. Neither requires an assumed comparison oracle. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Frontend ExportC X64Words AguaL AguaLArenaMemory AguaLFrontInductiveWorkSegment.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInductiveWorkSegment.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveMapSource.
Lemma mapped_lookup_source{A}kind(table:list(nat*A))ids values:
 Forall2(fun id value=>table_get table id=Some value)ids values->
 ExportC.mapM(ExportC.lookup kind table)ids=inr values.
Proof.
 intro Both;induction Both;[reflexivity|].
 cbn[ExportC.mapM];unfold ExportC.lookup at 1;rewrite H;cbn[ExportC.bind];rewrite IHBoth;reflexivity.
Qed.
Lemma mapped_lookup_projection{A B C}(lookup:B->ExportC.Result C)(field:A->B)records:
 ExportC.mapM lookup(map field records)=ExportC.mapM(fun record=>lookup(field record))records.
Proof. induction records;[reflexivity|cbn[map ExportC.mapM];rewrite IHrecords;reflexivity]. Qed.
Lemma paired_right_nth{A B}(P:A->B->Prop)left right:
 Forall2 P left right->forall index value,nth_error right index=Some value->
 exists handle,nth_error left index=Some handle/\P handle value.
Proof.
 intro Both;induction Both;intros index value Found;destruct index;cbn[nth_error]in Found|-*;try discriminate.
 - injection Found as <-;exists x;split;[reflexivity|exact H].
 - apply IHBoth;exact Found.
Qed.
Lemma paired_length{A B}(P:A->B->Prop)left right:Forall2 P left right->List.length left=List.length right.
Proof. intro Both;induction Both;cbn[List.length];congruence. Qed.
Theorem mapped_segment_meaning{A}(Meaning:mem->word->A->Prop)m output handles values:
 Forall2(Meaning m)handles values->WorkSegment m 71 output handles->
 forall index value,nth_error values index=Some value->
 Meaning m(readWord m(tier0 71)(add output(W(Z.of_nat index))))value.
Proof.
 intros Both[_[_ Segment]]index value Found.
 destruct(paired_right_nth _ _ _ Both index value Found)as[handle[At HasMeaning]].
 rewrite(Segment index handle At);exact HasMeaning.
Qed.
End AguaLFrontInductiveMapSource.
Print Assumptions AguaLFrontInductiveMapSource.mapped_segment_meaning.
