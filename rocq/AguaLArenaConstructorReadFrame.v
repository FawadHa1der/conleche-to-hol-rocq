(** A real constructor footprint preserves the complete read frame of every
    other constructor, including control cells and both tier arrays. *)
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaStoreReadFrame.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaProtectedMemory
 AguaLArenaProtectedObservations AguaLArenaStoreReadFrame.
Unset Implicit Arguments.
Module AguaLArenaConstructorReadFrame.
Theorem constructor_read_frame c d m mf:c<>d->ConstructorFrame c m mf->StoreReadFrame(constructorSchema d)m mf.
Proof.
 intros Different Frame;constructor.
 - apply(frame_sizes _ _ _ _ _ Frame).
 - apply protected_generation with(c:=c);exact Frame.
 - apply protected_open with(c:=c);exact Frame.
 - intros t Tier;apply protected_constructor_count with(c:=c);assumption.
 - intro t;apply protected_constructor_arrays with(c:=c);assumption.
Qed.
End AguaLArenaConstructorReadFrame.
Print Assumptions AguaLArenaConstructorReadFrame.constructor_read_frame.
