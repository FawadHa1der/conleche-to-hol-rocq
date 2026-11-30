(** All hydrated records and the ordered constructor pointer vector survive
    the actual permanent-array writes performed during installation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList AguaLFrontSourceConstantPayload
 AguaLFrontInductiveRuleVectorFrame AguaLFrontInductiveWorkCode AguaLFrontInductiveRecordOwnership AguaLFrontInductiveIdVector
 AguaLFrontInductiveTypeStored AguaLFrontInductiveCtorStored AguaLFrontInductiveRecStored AguaLFrontInductiveRecPermanentInputs
 AguaLFrontInductiveTypeVector AguaLFrontInductiveCtorVector AguaLFrontInductiveRecVector AguaLFrontInductiveOrderMemory.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList AguaLFrontSourceConstantPayload
 AguaLFrontInductiveRuleVectorFrame AguaLFrontInductiveWorkCode AguaLFrontInductiveRecordOwnership AguaLFrontInductiveIdVector
 AguaLFrontInductiveTypeStored AguaLFrontInductiveCtorStored AguaLFrontInductiveRecStored AguaLFrontInductiveRecPermanentInputs
 AguaLFrontInductiveTypeVector AguaLFrontInductiveCtorVector AguaLFrontInductiveRecVector AguaLFrontInductiveOrderMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveInstallInputs.
Local Opaque U W add.
Theorem install_type_stored m final base record:
 WordStoreFrame[68]%nat m final->TypeStored m base record->TypeStored final base record.
Proof.
 intros Frame Stored index Bound;specialize(Stored index Bound);unfold TypeFieldStored in *;destruct(typeFieldValue record index);try exact I.
 - destruct Stored as[Read Range];split;[rewrite(work_read_frame _ _ _ 70 _ Frame ltac:(cbn;intuition discriminate));exact Read|exact Range].
 - rewrite(work_read_frame _ _ _ 70 _ Frame ltac:(cbn;intuition discriminate));exact Stored.
 - destruct Stored as[pointer[Read[ending Parsed]]];exists pointer;split.
   + rewrite(work_read_frame _ _ _ 70 _ Frame ltac:(cbn;intuition discriminate));exact Read.
   + exists ending;unfold frontInput;rewrite(word_store_bytes _ _ _ Frame);exact Parsed.
 - destruct Stored as[pointer[Read[Count Vector]]];exists pointer;split.
   + rewrite(work_read_frame _ _ _ 70 _ Frame ltac:(cbn;intuition discriminate));exact Read.
   + split;[rewrite(work_read_frame _ _ _ 70 _ Frame ltac:(cbn;intuition discriminate));exact Count|].
     eapply id_vector_frame;[exact Frame|cbn;intuition discriminate|exact Vector].
Qed.
Theorem install_ctor_stored m final base record:
 WordStoreFrame[68]%nat m final->CtorStored m base record->CtorStored final base record.
Proof.
 intros Frame Stored index Bound;specialize(Stored index Bound);unfold CtorFieldStored in *;destruct(ctorFieldValue record index).
 - destruct value as[value|].
   + destruct Stored as[Flag[Read Range]];split;[rewrite(work_read_frame _ _ _ 70 _ Frame ltac:(cbn;intuition discriminate));exact Flag|split].
     * rewrite(work_read_frame _ _ _ 70 _ Frame ltac:(cbn;intuition discriminate));exact Read.
     * exact Range.
   + rewrite(work_read_frame _ _ _ 70 _ Frame ltac:(cbn;intuition discriminate));exact Stored.
 - destruct Stored as[Read Range];split;[rewrite(work_read_frame _ _ _ 70 _ Frame ltac:(cbn;intuition discriminate));exact Read|exact Range].
 - rewrite(work_read_frame _ _ _ 70 _ Frame ltac:(cbn;intuition discriminate));exact Stored.
 - destruct Stored as[pointer[Read[ending Parsed]]];exists pointer;split.
   + rewrite(work_read_frame _ _ _ 70 _ Frame ltac:(cbn;intuition discriminate));exact Read.
   + exists ending;unfold frontInput;rewrite(word_store_bytes _ _ _ Frame);exact Parsed.
Qed.
Theorem install_type_vector m final base records:
 WordStoreFrame[68]%nat m final->TypeVector m base records->TypeVector final base records.
Proof.
 intros Frame Vector index record Found;destruct(Vector index record Found)as[Owned Stored];split.
 - eapply record_owned_frame;[exact Frame|cbn;intuition discriminate|exact Owned].
 - eapply install_type_stored;[exact Frame|exact Stored].
Qed.
Theorem install_ctor_vector m final base records:
 WordStoreFrame[68]%nat m final->CtorVector m base records->CtorVector final base records.
Proof.
 intros Frame Vector index record Found;destruct(Vector index record Found)as[Owned Stored];split.
 - eapply record_owned_frame;[exact Frame|cbn;intuition discriminate|exact Owned].
 - eapply install_ctor_stored;[exact Frame|exact Stored].
Qed.
Theorem install_rec_vector m final base records:
 WordStoreFrame[68]%nat m final->RecVector m base records->RecVector final base records.
Proof.
 intros Frame Vector index record Found;destruct(Vector index record Found)as[Owned Stored];split.
 - eapply record_owned_frame;[exact Frame|cbn;intuition discriminate|exact Owned].
 - eapply rec_permanent_frame;[exact Frame|exact Stored].
Qed.
Theorem install_order_prefix m final base pointers:
 WordStoreFrame[68]%nat m final->OrderPrefix m base pointers->OrderPrefix final base pointers.
Proof.
 intros Frame Prefix index pointer Found;rewrite(work_read_frame _ _ _ 71 _ Frame ltac:(cbn;intuition discriminate));apply Prefix;exact Found.
Qed.
End AguaLFrontInductiveInstallInputs.
Print Assumptions AguaLFrontInductiveInstallInputs.install_order_prefix.
