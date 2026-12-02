(** Hoist mutations retain the concrete universe-list counts, records,
    and tagged pool words used by full declaration readback. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaStoreReadFrame AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation AguaLHoistFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaStoreReadFrame AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation AguaLHoistFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistUniverseFrame.
Theorem record before after tier position:
 HoistFrame before after->universeListRecord after tier position=universeListRecord before tier position.
Proof.
 intro Frame;unfold universeListRecord.
 rewrite(read_framed_field _ before after tier position(W 0)(AguaLHoistFrame.store CLevels before after Frame)),
 (read_framed_field _ before after tier position(W 1)(AguaLHoistFrame.store CLevels before after Frame)).
 apply pool_words_arrays_frame;apply(hoist_frame_arrays _ _ Frame);try discriminate;cbn[arr tier0];lia.
Qed.
Theorem tier rows before after t:
 HoistFrame before after->U t<2->UniverseListTierObserved rows before t->UniverseListTierObserved rows after t.
Proof.
 intros Frame Tier[Count Records];constructor.
 - rewrite(read_frame_count _ _ _(AguaLHoistFrame.store CLevels before after Frame)t Tier);exact Count.
 - intros position value Found;rewrite(record before after t position Frame);exact(Records position value Found).
Qed.
Theorem observed graph before after:
 HoistFrame before after->UniverseListsObserved graph before->UniverseListsObserved graph after.
Proof.
 intros Frame[Open[Low High]];split.
 - rewrite(hoist_frame_low _ _ Frame(W 1))by(vm_compute;reflexivity);exact Open.
 - split;apply tier with(before:=before);[exact Frame|vm_compute;reflexivity|exact Low|exact Frame|vm_compute;reflexivity|exact High].
Qed.
End AguaLHoistUniverseFrame.
Print Assumptions AguaLHoistUniverseFrame.observed.
