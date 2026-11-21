(** The constructor-ID vector is published as pointer and count in a
    record, while the separate list arena retains every allocated vector. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkFrame AguaLFrontInductiveWorkSegment
 AguaLFrontInductiveFieldPutCode AguaLFrontInductiveFieldStoreFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkFrame AguaLFrontInductiveWorkSegment
 AguaLFrontInductiveFieldPutCode AguaLFrontInductiveFieldStoreFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveNListIdsMemory.
Definition indNListIdsMemory m kind base offset vector count:=
 indFieldMemory(indFieldMemory m kind base offset vector)kind base(add offset(W 1))count.
Theorem ind_nlist_ids_fields_frame m kind base offset vector count:
 U kind<>3->WordStoreFrame[70]%nat m(indNListIdsMemory m kind base offset vector count).
Proof.
 intro Kind;unfold indNListIdsMemory;eapply word_store_trans;apply ind_field_records_frame;exact Kind.
Qed.
Theorem ind_nlist_ids_fields_lists m kind base offset vector count:
 U kind<>3->words(indNListIdsMemory m kind base offset vector count)(tier0 71)=words m(tier0 71).
Proof.
 intro Kind;apply(word_store_arrays _ _ _(ind_nlist_ids_fields_frame m kind base offset vector count Kind)).
 cbn;intuition discriminate.
Qed.
Theorem ind_nlist_ids_fields_segment m kind base offset vector count values:
 U kind<>3->WorkReady m 71->WorkSegment m 71 vector values->
 WorkReady(indNListIdsMemory m kind base offset vector count)71/\
 WorkSegment(indNListIdsMemory m kind base offset vector count)71 vector values/\
 WorkPrefix m(indNListIdsMemory m kind base offset vector count)71(readWord m(tier0 71)(W 0)).
Proof.
 intros Kind Ready Segment;pose proof(ind_nlist_ids_fields_lists m kind base offset vector count Kind)as Lists.
 split;[eapply work_ready_array;[exact Lists|exact Ready]|split].
 - eapply work_segment_array;[exact Lists|exact Segment].
 - apply work_prefix_array;exact Lists.
Qed.
End AguaLFrontInductiveNListIdsMemory.
Print Assumptions AguaLFrontInductiveNListIdsMemory.ind_nlist_ids_fields_segment.
