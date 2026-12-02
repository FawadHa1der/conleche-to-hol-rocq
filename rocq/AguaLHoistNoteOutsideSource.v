(** Source bounds and the distinct marked stack derive the footprint of
    one physical note outside its target and stack slices. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax SourceHoistIndex SourceHoistNoteFold SourceHoistStackBounds
 X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning AguaLPrepFrontWriteMeaning AguaLPrepareUsedMeaning
 AguaLHoistSourceIndex AguaLHoistIndexGet AguaLHoistNote AguaLHoistNoteMemory AguaLHoistNoteDecision
 AguaLHoistNoteState AguaLHoistNoteOutside.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning AguaLPrepFrontWriteMeaning AguaLPrepareUsedMeaning
 AguaLHoistSourceIndex AguaLHoistIndexGet AguaLHoistNote AguaLHoistNoteMemory AguaLHoistNoteState AguaLHoistNoteOutside.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistNoteOutsideSource.
Local Opaque U W add readWord.
Theorem one m table lookup key name index current target stack count total sourceIndex sourceCurrent targets entries:
 IndexMeaning m table lookup->FrontNameMeaning m key name->SourceHoistIndex.Bounded(List.length targets)lookup->
 U index=Z.of_nat sourceIndex->U current=Z.of_nat sourceCurrent->
 (sourceIndex<List.length targets)%nat->(sourceCurrent<List.length targets)%nat->
 NoteState m target stack total count targets entries->
 Outside target stack total m(noteMemory m index current target stack count(indexResult table key)).
Proof.
 intros Meaning Name Bounded Index Current IndexBound CurrentBound[Geometry Total Targets Stack Count Marks Distinct].
 assert(Size:Z.of_nat(List.length targets)<wordModulus)by(rewrite <-Total;exact(proj2(U_range total))).
 pose proof(AguaLHoistNoteDecision.source_guard m table lookup key name index current target sourceIndex sourceCurrent targets
 (List.length targets)Meaning Name Bounded Index Current IndexBound CurrentBound Size eq_refl Targets)as Guard.
 change(noteGuard m index current target(indexResult table key)=
 SourceHoistNoteFold.eligible sourceIndex sourceCurrent targets(SourceHoistIndex.get lookup name))in Guard.
 destruct(SourceHoistIndex.get lookup name)as[chosen|]eqn:Found.
 - destruct(SourceHoistNoteFold.eligible sourceIndex sourceCurrent targets(Some chosen))eqn:Active.
   + assert(Chosen:(chosen<List.length targets)%nat)by(exact(Bounded name chosen Found)).
     pose proof(SourceHoistNoteFold.eligible_fresh sourceIndex sourceCurrent targets chosen Chosen Active)as Empty.
     pose proof(SourceHoistStackBounds.fresh_room targets entries chosen Marks Distinct Empty)as Room.
     assert(Cursor:U count<U total)by(rewrite Count,Total;lia).
     assert(Lookup:indexResult table key=indexWord chosen).
     { rewrite(lookup_meaning m table lookup key name Meaning Name),Found;reflexivity. }
     assert(Physical:noteGuard m index current target(indexWord chosen)=true)by(rewrite <-Lookup;exact Guard).
     rewrite Lookup,(note_mark_memory m index current target stack count chosen Physical).
     apply AguaLHoistNoteOutside.write;[exact Geometry|exact Cursor|].
     rewrite(preparation_index_unsigned total chosen)by(rewrite Total;lia);rewrite Total;lia.
   + unfold noteMemory;rewrite Guard;apply AguaLHoistNoteOutside.refl.
 - unfold noteMemory;rewrite Guard;apply AguaLHoistNoteOutside.refl.
Qed.
End AguaLHoistNoteOutsideSource.
Print Assumptions AguaLHoistNoteOutsideSource.one.
