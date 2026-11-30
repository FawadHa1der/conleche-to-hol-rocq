(** Source lookup-map success derives the per-type constructor counts used by
    the nested ordering loop, together with indexed paired-list witnesses. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes ExportC AguaLFrontInductiveMapSource AguaLFrontInductiveOrderPositions.
Import ListNotations ScanTypes AguaLFrontInductiveMapSource AguaLFrontInductiveOrderPositions.
Unset Implicit Arguments.
Module AguaLFrontInductiveOrderListings.
Theorem source_map_pairs{A B}(f:A->ExportC.Result B)items values:
 ExportC.mapM f items=inr values->Forall2(fun item value=>f item=inr value)items values.
Proof.
 revert values;induction items as[|item items IH];intros values Run;cbn[ExportC.mapM]in Run.
 - injection Run as <-;constructor.
 - destruct(f item)as[error|value]eqn:Head;cbn[ExportC.bind]in Run;[discriminate|].
   destruct(ExportC.mapM f items)as[error|rest]eqn:Tail;cbn[ExportC.bind]in Run;[discriminate|].
   injection Run as <-;constructor;[exact Head|apply IH;reflexivity].
Qed.
Theorem source_map_length{A B}(f:A->ExportC.Result B)items values:
 ExportC.mapM f items=inr values->List.length items=List.length values.
Proof. intro Run;eapply paired_length;apply source_map_pairs;exact Run. Qed.
Theorem source_listed_counts lookup records listed:
 ExportC.mapM(fun record=>ExportC.mapM(ExportC.name lookup)(typeCtors record))records=inr listed->
 Forall2(fun record names=>List.length(typeCtors record)=List.length names)records listed.
Proof.
 intro Run;pose proof(source_map_pairs _ _ _ Run)as Pairs;clear Run;induction Pairs.
 - constructor.
 - constructor;[eapply source_map_length;exact H|exact IHPairs].
Qed.
Theorem listed_slice_bound{A}(listed:list(list A))index names:nth_error listed index=Some names->
 listedStart listed index+List.length names<=List.length(List.concat listed).
Proof. intro Found;rewrite(listed_split listed index names Found);unfold listedStart;rewrite !length_app;lia. Qed.
Theorem paired_left_nth{A B}(P:A->B->Prop)left right:
 Forall2 P left right->forall index value,nth_error left index=Some value->
 exists paired,nth_error right index=Some paired/\P value paired.
Proof.
 intro Both;induction Both;intros index value Found;destruct index;cbn[nth_error]in Found|-*;try discriminate.
 - injection Found as <-;exists y;split;[reflexivity|exact H].
 - apply IHBoth;exact Found.
Qed.
End AguaLFrontInductiveOrderListings.
Print Assumptions AguaLFrontInductiveOrderListings.source_listed_counts.
