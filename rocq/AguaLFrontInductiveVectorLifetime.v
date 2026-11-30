(** Actual list appends retain parsed type records and previously constructed
    name/expression vectors, including nested constructor-ID allocations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontTenSourceState AguaLFrontDeclMeaningFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkFrame AguaLFrontInductiveWorkSegment AguaLFrontInductiveFieldStoreFrame
 AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeLifetime AguaLFrontInductiveTypeVector
 AguaLFrontInductiveCtorLifetime AguaLFrontInductiveCtorVector AguaLFrontInductiveRecLifetime AguaLFrontInductiveRecVector
 AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontTenSourceState AguaLFrontDeclMeaningFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkFrame AguaLFrontInductiveWorkSegment AguaLFrontInductiveFieldStoreFrame
 AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeLifetime AguaLFrontInductiveTypeVector
 AguaLFrontInductiveCtorLifetime AguaLFrontInductiveCtorVector AguaLFrontInductiveRecLifetime AguaLFrontInductiveRecVector
 AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveVectorLifetime.
Local Opaque U W add.
Theorem type_vector_list_growth m final base records:
 TypeVector m base records->WorkReady final 71->
 U(readWord m(tier0 71)(W 0))<=U(readWord final(tier0 71)(W 0))->
 WorkPrefix m final 71(readWord m(tier0 71)(W 0))->WordStoreFrame[71]%nat m final->TypeVector final base records.
Proof.
 intros Vector Lists Growth Prefix Frame index record Found.
 destruct(Vector index record Found)as[Owned Stored].
 assert(Records:words final(tier0 70)=words m(tier0 70)).
 { apply(word_store_arrays _ _ _ Frame);simpl;intuition discriminate. }
 eapply type_stored_retained;[exact Owned|exact Stored| |exact Lists| |exact Growth| |exact Prefix|].
 - eapply work_ready_array;[exact Records|exact(proj1 Owned)].
 - unfold readWord;rewrite Records;lia.
 - apply work_prefix_array;exact Records.
 - apply(word_store_widen[71]%nat[70;71]%nat m final);[cbn;intuition|exact Frame].
Qed.
Theorem rec_vector_list_growth m final base records:
 RecVector m base records->WorkReady final 71->
 U(readWord m(tier0 71)(W 0))<=U(readWord final(tier0 71)(W 0))->
 WorkPrefix m final 71(readWord m(tier0 71)(W 0))->WordStoreFrame[71]%nat m final->RecVector final base records.
Proof.
 intros Vector Lists Growth Prefix Frame index record Found.
 destruct(Vector index record Found)as[Owned Stored].
 assert(Records:words final(tier0 70)=words m(tier0 70)).
 { apply(word_store_arrays _ _ _ Frame);simpl;intuition discriminate. }
 eapply rec_stored_retained;[exact Owned|exact Stored| |exact Lists| |exact Growth| |exact Prefix|].
 - eapply work_ready_array;[exact Records|exact(proj1 Owned)].
 - unfold readWord;rewrite Records;lia.
 - apply work_prefix_array;exact Records.
 - apply(word_store_widen[71]%nat[70;71]%nat m final);[cbn;intuition|exact Frame].
Qed.
Theorem ctor_vector_list_frame m final base records:
 CtorVector m base records->WordStoreFrame[71]%nat m final->CtorVector final base records.
Proof.
 intros Vector Frame index record Found;destruct(Vector index record Found)as[Owned Stored].
 assert(Records:words final(tier0 70)=words m(tier0 70)).
 { apply(word_store_arrays _ _ _ Frame);simpl;intuition discriminate. }
 eapply ctor_stored_retained;[exact Owned|exact Stored| | | |].
 - eapply work_ready_array;[exact Records|exact(proj1 Owned)].
 - unfold readWord;rewrite Records;lia.
 - apply work_prefix_array;exact Records.
 - apply(word_store_widen[71]%nat[70;71]%nat m final);[cbn;intuition|exact Frame].
Qed.
Theorem name_vector_list_retained names levels lists graph persistent scratch m final handles nameHandles levelHandles raw base values vectorWords:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 WorkReady m 71->WorkSegment m 71 base vectorWords->List.length vectorWords=List.length values->
 NameVector m base values->WorkPrefix m final 71(readWord m(tier0 71)(W 0))->NameVector final base values.
Proof.
 intros Before After Ready Segment Length Vector Prefix index value Found.
 assert(Inside:(index<List.length vectorWords)%nat).
 { rewrite Length;apply nth_error_Some;rewrite Found;discriminate. }
 rewrite Prefix by exact(proj2(work_segment_address m 71 base vectorWords index Ready Segment Inside)).
 eapply declaration_name_frame;[exact Before|exact After|apply Vector;exact Found].
Qed.
Theorem expression_vector_list_retained names levels lists graph persistent scratch m final handles nameHandles levelHandles raw base values vectorWords:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 WorkReady m 71->WorkSegment m 71 base vectorWords->List.length vectorWords=List.length values->
 ExprVector levels m base values->WorkPrefix m final 71(readWord m(tier0 71)(W 0))->ExprVector levels final base values.
Proof.
 intros Before After Ready Segment Length Vector Prefix index value Found.
 assert(Inside:(index<List.length vectorWords)%nat).
 { rewrite Length;apply nth_error_Some;rewrite Found;discriminate. }
 rewrite Prefix by exact(proj2(work_segment_address m 71 base vectorWords index Ready Segment Inside)).
 eapply declaration_expression_frame;[exact Before|exact After|apply Vector;exact Found].
Qed.
End AguaLFrontInductiveVectorLifetime.
Print Assumptions AguaLFrontInductiveVectorLifetime.expression_vector_list_retained.
