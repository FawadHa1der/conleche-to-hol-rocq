(** Compose a real constructor footprint with the actual metadata-only tail. *)
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaProtectedMemory AguaLArenaProtectedObservations
 AguaLArenaExtraConstructorFrame AguaLMetadataFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaProtectedMemory AguaLArenaProtectedObservations
 AguaLArenaExtraConstructorFrame AguaLMetadataFrame.
Unset Implicit Arguments.
Module AguaLMetadataExtraFrame.
Theorem constructor_extra_frame c column m mf:ConstructorFrame c m mf->ExtraConstructorFrame c column m mf.
Proof.
 intro Frame;constructor.
 - intros a Col Record Slot Control;apply(frame_arrays _ _ _ _ _ Frame);assumption.
 - intros i A B;apply(frame_control _ _ _ _ _ Frame);assumption.
 - apply(frame_sizes _ _ _ _ _ Frame).
Qed.
Theorem metadata_extra_frame c column m mf:column<>1%nat->MetadataFrame column m mf->ExtraConstructorFrame c column m mf.
Proof.
 intros Control Frame;constructor.
 - intros a Col Record Slot Ctl;apply(metadata_words _ _ _ Frame);exact Col.
 - intros i A B;unfold readWord;rewrite(metadata_words _ _ _ Frame(tier0 1));[reflexivity|cbn[arr tier0];congruence].
 - apply(metadata_sizes _ _ _ Frame).
Qed.
End AguaLMetadataExtraFrame.
