(** Hoist workspace and visited writes retain the concrete name stores
    and therefore every physical name readback and its source index. *)
From Stdlib Require Import micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaNameStores AguaLArenaReadFrameStores AguaLFrontNameMeaning AguaLHoistFrame AguaLHoistSourceIndex.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaNameStores AguaLArenaReadFrameStores AguaLFrontNameMeaning AguaLHoistFrame AguaLHoistSourceIndex.
Unset Implicit Arguments.
Module AguaLHoistNamesFrame.
Theorem stores graph m final:HoistFrame m final->NameStores graph m->NameStores graph final.
Proof.
 intros Frame Before;eapply name_stores_read_frame.
 - apply AguaLHoistFrame.store;exact Frame.
 - apply AguaLHoistFrame.store;exact Frame.
 - apply AguaLHoistFrame.store;exact Frame.
 - apply(hoist_frame_arrays _ _ Frame);[cbn[arr];lia|discriminate].
 - apply(hoist_frame_arrays _ _ Frame);[cbn[arr];lia|discriminate].
 - exact Before.
Qed.
Theorem name graph m final key value:
 HoistFrame m final->NameStores graph m->FrontNameMeaning m key value->FrontNameMeaning final key value.
Proof.
 intros Frame Before Read;apply(same_names graph m final Before(stores graph m final Frame Before)key value);exact Read.
Qed.
Theorem index graph m final table source:
 HoistFrame m final->NameStores graph m->IndexMeaning m table source->IndexMeaning final table source.
Proof.
 intros Frame Before Meaning;apply(AguaLHoistSourceIndex.frame graph m final table source Before(stores graph m final Frame Before));exact Meaning.
Qed.
End AguaLHoistNamesFrame.
Print Assumptions AguaLHoistNamesFrame.index.
