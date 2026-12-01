(** Retained constructor stores survive the actual frontend control reset. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaLevelPhysical AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaNameLevelState
 AguaLFrontResetCode AguaLFrontResetFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaLevelPhysical AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaNameLevelState
 AguaLFrontResetCode AguaLFrontResetFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontResetStores.
Lemma reset_control_below i:U i<64->~ResetControl i.
Proof.
 intros Low [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|Impossible]]]]]]]]];
 try contradiction;vm_compute in Low;discriminate.
Qed.
Theorem reset_store_read c m:StoreReadFrame(constructorSchema c)m(frontResetMemory m).
Proof.
 constructor.
 - apply reset_size.
 - apply reset_other_control,reset_control_below;vm_compute;reflexivity.
 - apply reset_other_control,reset_control_below;vm_compute;reflexivity.
 - intros t Tier;destruct(tier_word_cases t Tier)as[T|T];subst t;unfold count;
   destruct c;apply reset_other_control,reset_control_below;vm_compute;reflexivity.
 - intro t;split;apply reset_arrays;intro Same;apply(f_equal arr)in Same;destruct c;discriminate.
Qed.
Theorem reset_name_level names levels m:NameLevelState names levels m->NameLevelState names levels(frontResetMemory m).
Proof.
 intro State;eapply name_level_state_read_frame.
 - intro c;apply reset_store_read.
 - apply reset_arrays;discriminate.
 - apply reset_arrays;discriminate.
 - intro t;apply reset_arrays;intro Same;apply(f_equal arr)in Same;discriminate.
 - intro t;apply reset_arrays;intro Same;apply(f_equal arr)in Same;discriminate.
 - intro t;apply reset_arrays;intro Same;apply(f_equal arr)in Same;discriminate.
 - exact State.
Qed.
End AguaLFrontResetStores.
Print Assumptions AguaLFrontResetStores.reset_name_level.
