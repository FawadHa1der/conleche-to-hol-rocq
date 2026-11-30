(** Parsed record metadata survives the exact temporary-level footprint. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLTemporaryLevelMemory AguaLTemporaryLevelStores AguaLTemporaryLevelReset AguaLFrontInputList AguaLFrontSourceConstantPayload AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleSeen AguaLFrontInductiveRuleVector AguaLFrontInductiveIdVector AguaLFrontInductiveTypeStored AguaLFrontInductiveCtorStored AguaLFrontInductiveRecStored.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLTemporaryLevelMemory AguaLTemporaryLevelStores AguaLTemporaryLevelReset AguaLFrontInputList AguaLFrontSourceConstantPayload AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleSeen AguaLFrontInductiveRuleVector AguaLFrontInductiveIdVector AguaLFrontInductiveTypeStored AguaLFrontInductiveCtorStored AguaLFrontInductiveRecStored.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import AguaLTemporaryLevelInductiveRecords AguaLFrontInductiveTypeVector AguaLFrontInductiveCtorVector AguaLFrontInductiveRecVector AguaLFrontInductiveVectorOwnership AguaLFrontInductiveOrderMemory AguaLFrontTenSourceState AguaLTemporaryLevelSourceState AguaLFrontDeclMeaningFrame AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector.
Import AguaLTemporaryLevelInductiveRecords AguaLFrontInductiveTypeVector AguaLFrontInductiveCtorVector AguaLFrontInductiveRecVector AguaLFrontInductiveVectorOwnership AguaLFrontInductiveOrderMemory AguaLFrontTenSourceState AguaLTemporaryLevelSourceState AguaLFrontDeclMeaningFrame AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector.
Module AguaLTemporaryLevelInductiveVectors.
Theorem temporary_level_type_vector m final base records:
 TemporaryLevelFrame m final->TypeVector m base records->TypeVector final base records.
Proof.
 intros Frame Vector index record Found;destruct(Vector index record Found)as[Owned Stored];split.
 - eapply record_owned_frame;[exact(temporary_level_arrays _ _ Frame)|simpl;intuition discriminate|exact Owned].
 - eapply temporary_level_type_stored;eassumption.
Qed.
Theorem temporary_level_ctor_vector m final base records:
 TemporaryLevelFrame m final->CtorVector m base records->CtorVector final base records.
Proof.
 intros Frame Vector index record Found;destruct(Vector index record Found)as[Owned Stored];split.
 - eapply record_owned_frame;[exact(temporary_level_arrays _ _ Frame)|simpl;intuition discriminate|exact Owned].
 - eapply temporary_level_ctor_stored;eassumption.
Qed.
Theorem temporary_level_rec_vector m final base records:
 TemporaryLevelFrame m final->RecVector m base records->RecVector final base records.
Proof.
 intros Frame Vector index record Found;destruct(Vector index record Found)as[Owned Stored];split.
 - eapply record_owned_frame;[exact(temporary_level_arrays _ _ Frame)|simpl;intuition discriminate|exact Owned].
 - eapply temporary_level_rec_stored;eassumption.
Qed.
Theorem temporary_level_vector_owned m final base count:
 TemporaryLevelFrame m final->VectorOwned m base count->VectorOwned final base count.
Proof.
 intros Frame Owned;unfold VectorOwned,WorkReady,WorkSmall,WorkBlock,readWord in *.
 rewrite(temporary_level_array _ _ (tier0 71)Frame)by discriminate;exact Owned.
Qed.
Theorem temporary_level_order_prefix m final base values:
 TemporaryLevelFrame m final->OrderPrefix m base values->OrderPrefix final base values.
Proof.
 intros Frame Prefix index value Found;rewrite(temporary_level_frame_word _ _ 71 _ Frame)by(simpl;intuition discriminate);apply Prefix;exact Found.
Qed.
Theorem temporary_level_name_vector names levels lists graph persistent scratch m final handles nameHandles levelHandles raw base values:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->TemporaryLevelFrame m final->
 NameVector m base values->NameVector final base values.
Proof.
 intros State Frame Vector index value Found;rewrite(temporary_level_frame_word _ _ 71 _ Frame)by(simpl;intuition discriminate).
 eapply declaration_name_frame;[exact State|eapply temporary_level_source_state;try exact State;try exact Frame;reflexivity|apply Vector;exact Found].
Qed.
Theorem temporary_level_expression_vector names levels lists graph persistent scratch m final handles nameHandles levelHandles raw base values:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->TemporaryLevelFrame m final->
 ExprVector levels m base values->ExprVector levels final base values.
Proof.
 intros State Frame Vector index value Found;rewrite(temporary_level_frame_word _ _ 71 _ Frame)by(simpl;intuition discriminate).
 eapply declaration_expression_frame;[exact State|eapply temporary_level_source_state;try exact State;try exact Frame;reflexivity|apply Vector;exact Found].
Qed.
End AguaLTemporaryLevelInductiveVectors.
Print Assumptions AguaLTemporaryLevelInductiveVectors.temporary_level_expression_vector.
