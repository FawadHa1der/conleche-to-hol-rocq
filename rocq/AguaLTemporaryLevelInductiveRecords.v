(** Parsed record metadata survives the exact temporary-level footprint. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLTemporaryLevelMemory AguaLTemporaryLevelStores AguaLTemporaryLevelReset AguaLFrontInputList AguaLFrontSourceConstantPayload AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleSeen AguaLFrontInductiveRuleVector AguaLFrontInductiveIdVector AguaLFrontInductiveTypeStored AguaLFrontInductiveCtorStored AguaLFrontInductiveRecStored.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLTemporaryLevelMemory AguaLTemporaryLevelStores AguaLTemporaryLevelReset AguaLFrontInputList AguaLFrontSourceConstantPayload AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleSeen AguaLFrontInductiveRuleVector AguaLFrontInductiveIdVector AguaLFrontInductiveTypeStored AguaLFrontInductiveCtorStored AguaLFrontInductiveRecStored.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTemporaryLevelInductiveRecords.
Theorem temporary_level_list_pointer m final pointer values:
 TemporaryLevelFrame m final->ListPointer m pointer values->ListPointer final pointer values.
Proof.
 intros Frame[ending Parsed];exists ending;unfold frontInput;rewrite(word_store_bytes _ _ _(temporary_level_arrays _ _ Frame));exact Parsed.
Qed.
Theorem temporary_level_rule_vector m final base values:
 TemporaryLevelFrame m final->RuleVector m base values->RuleVector final base values.
Proof.
 intros Frame Vector index record Found;destruct(Vector index record Found)as[Owned Stored];split.
 - unfold RuleOwned,WorkReady,WorkSmall,WorkBlock,readWord in *.
   rewrite(temporary_level_array _ _ (tier0 71)Frame)by discriminate;exact Owned.
 - intros field Bound;rewrite(temporary_level_frame_word _ _ 71 _ Frame)by(simpl;intuition discriminate);apply Stored;exact Bound.
Qed.
Theorem temporary_level_type_stored m final base record:
 TemporaryLevelFrame m final->TypeStored m base record->TypeStored final base record.
Proof.
 intros Frame Stored index Bound;specialize(Stored index Bound);unfold TypeFieldStored in *;destruct(typeFieldValue record index).
 - exact I.
 - rewrite(temporary_level_frame_word _ _ 70 _ Frame)by(simpl;intuition discriminate);exact Stored.
 - rewrite(temporary_level_frame_word _ _ 70 _ Frame)by(simpl;intuition discriminate);exact Stored.
 - destruct Stored as[pointer[At Parsed]];exists pointer;split.
   + rewrite(temporary_level_frame_word _ _ 70 _ Frame)by(simpl;intuition discriminate);exact At.
   + eapply temporary_level_list_pointer;eassumption.
 - destruct Stored as[pointer[At[Size Vector]]];exists pointer;split.
   + rewrite(temporary_level_frame_word _ _ 70 _ Frame)by(simpl;intuition discriminate);exact At.
   + split;[rewrite(temporary_level_frame_word _ _ 70 _ Frame)by(simpl;intuition discriminate);exact Size|].
     eapply id_vector_frame;[exact(temporary_level_arrays _ _ Frame)|simpl;intuition discriminate|exact Vector].
Qed.
Theorem temporary_level_ctor_stored m final base record:
 TemporaryLevelFrame m final->CtorStored m base record->CtorStored final base record.
Proof.
 intros Frame Stored index Bound;specialize(Stored index Bound);unfold CtorFieldStored in *;destruct(ctorFieldValue record index).
 - destruct value;rewrite !(temporary_level_frame_word _ _ 70 _ Frame)by(simpl;intuition discriminate);exact Stored.
 - rewrite(temporary_level_frame_word _ _ 70 _ Frame)by(simpl;intuition discriminate);exact Stored.
 - rewrite(temporary_level_frame_word _ _ 70 _ Frame)by(simpl;intuition discriminate);exact Stored.
 - destruct Stored as[pointer[At Parsed]];exists pointer;split.
   + rewrite(temporary_level_frame_word _ _ 70 _ Frame)by(simpl;intuition discriminate);exact At.
   + eapply temporary_level_list_pointer;eassumption.
Qed.
Theorem temporary_level_rec_stored m final base record:
 TemporaryLevelFrame m final->RecStored m base record->RecStored final base record.
Proof.
 intros Frame Stored index Bound;specialize(Stored index Bound);unfold RecFieldStored in *;destruct(recFieldValue record index).
 - exact I.
 - rewrite(temporary_level_frame_word _ _ 70 _ Frame)by(simpl;intuition discriminate);exact Stored.
 - rewrite(temporary_level_frame_word _ _ 70 _ Frame)by(simpl;intuition discriminate);exact Stored.
 - destruct Stored as[pointer[At Parsed]];exists pointer;split.
   + rewrite(temporary_level_frame_word _ _ 70 _ Frame)by(simpl;intuition discriminate);exact At.
   + eapply temporary_level_list_pointer;eassumption.
 - destruct Stored as[pointer[At[Size Vector]]];exists pointer;split.
   + rewrite(temporary_level_frame_word _ _ 70 _ Frame)by(simpl;intuition discriminate);exact At.
   + split;[rewrite(temporary_level_frame_word _ _ 70 _ Frame)by(simpl;intuition discriminate);exact Size|].
     eapply temporary_level_rule_vector;eassumption.
Qed.
End AguaLTemporaryLevelInductiveRecords.
Print Assumptions AguaLTemporaryLevelInductiveRecords.temporary_level_type_stored.
Print Assumptions AguaLTemporaryLevelInductiveRecords.temporary_level_rec_stored.
