(** Every physical note in the ordered traversal retains the enclosing
    order vector and workspace cells outside the target/stack slices. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax SourceHoistIndex SourceHoistNoteFold X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLFrontNameMeaning
 AguaLHoistSourceIndex AguaLHoistIndexGet AguaLHoistNote AguaLHoistNoteFrame AguaLHoistNotesFold
 AguaLHoistNamesFrame AguaLHoistNoteState AguaLHoistNotesSource AguaLHoistKeyGroups AguaLHoistNoteOutside AguaLHoistNoteOutsideSource.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLFrontNameMeaning AguaLHoistSourceIndex AguaLHoistIndexGet
 AguaLHoistNote AguaLHoistNoteState AguaLHoistNoteOutside.
Unset Implicit Arguments.
Module AguaLHoistNotesOutside.
Theorem fold graph table lookup index current target stack total sourceIndex sourceCurrent words:
 forall m count targets entries names,
 NameStores graph m->IndexMeaning m table lookup->Forall2(FrontNameMeaning m)words names->
 SourceHoistIndex.Bounded(List.length targets)lookup->
 U index=Z.of_nat sourceIndex->U current=Z.of_nat sourceCurrent->
 (sourceIndex<List.length targets)%nat->(sourceCurrent<List.length targets)%nat->
 NoteState m target stack total count targets entries->
 Outside target stack total m(snd(AguaLHoistNotesFold.notes table index current target stack words count m)).
Proof.
 induction words as[|key words IH];intros m count targets entries names Stores Meaning Names Bounded Index Current IndexBound CurrentBound State.
 - apply AguaLHoistNoteOutside.refl.
 - inversion Names as[|k name keys rest Name Rest];subst.
   pose proof(AguaLHoistNotesSource.one m table lookup key name index current target stack count total sourceIndex sourceCurrent targets entries
    Meaning Name Bounded Index Current IndexBound CurrentBound State)as Next.
   pose proof(AguaLHoistNoteFrame.frame m index current target stack count(indexResult table key))as Frame.
   pose proof(AguaLHoistNoteOutsideSource.one m table lookup key name index current target stack count total sourceIndex sourceCurrent targets entries
    Meaning Name Bounded Index Current IndexBound CurrentBound State)as First.
   cbn[AguaLHoistNotesFold.notes];eapply AguaLHoistNoteOutside.trans;[exact First|].
   apply IH with(targets:=fst(SourceHoistNoteFold.step sourceIndex sourceCurrent(SourceHoistIndex.get lookup name)targets entries))
    (entries:=snd(SourceHoistNoteFold.step sourceIndex sourceCurrent(SourceHoistIndex.get lookup name)targets entries))(names:=rest).
   + exact(AguaLHoistNamesFrame.stores graph m _ Frame Stores).
   + exact(AguaLHoistNamesFrame.index graph m _ table lookup Frame Stores Meaning).
   + eapply AguaLHoistKeyGroups.relation_mono;[|exact Rest].
     intros handle value Read;exact(AguaLHoistNamesFrame.name graph m _ handle value Frame Stores Read).
   + rewrite SourceHoistNoteFold.step_length;exact Bounded.
   + exact Index.
   + exact Current.
   + rewrite SourceHoistNoteFold.step_length;exact IndexBound.
   + rewrite SourceHoistNoteFold.step_length;exact CurrentBound.
   + exact Next.
Qed.
Theorem control table index current target stack words:
 forall count m address,
 readWord(snd(AguaLHoistNotesFold.notes table index current target stack words count m))(tier0 1)address=
 readWord m(tier0 1)address.
Proof.
 induction words as[|key words IH];intros count m address;cbn[AguaLHoistNotesFold.notes snd];[reflexivity|].
 rewrite IH;apply AguaLHoistNoteFrame.frontier.
Qed.
End AguaLHoistNotesOutside.
Print Assumptions AguaLHoistNotesOutside.fold.
Print Assumptions AguaLHoistNotesOutside.control.
