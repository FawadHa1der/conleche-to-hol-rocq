(** Ordered physical name notes refine source mark/push folding. Concrete
    name meanings and the source name index survive every workspace write. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax SourceHoistIndex SourceHoistStackBounds SourceHoistNoteFold
 X64Words AguaL AguaLArenaNameStores AguaLFrontNameMeaning AguaLHoistSourceIndex AguaLHoistIndexGet
 AguaLHoistNote AguaLHoistNoteFrame AguaLHoistNoteSource AguaLHoistNotesFold
 AguaLHoistNamesFrame AguaLHoistNoteState AguaLHoistKeyGroups.
Import ListNotations X64Words AguaL AguaLArenaNameStores AguaLFrontNameMeaning AguaLHoistSourceIndex AguaLHoistIndexGet
 AguaLHoistNote AguaLHoistNoteState.
Unset Implicit Arguments.
Module AguaLHoistNotesSource.
Theorem one m table lookup key name index current target stack count total sourceIndex sourceCurrent targets entries:
 IndexMeaning m table lookup->FrontNameMeaning m key name->SourceHoistIndex.Bounded(List.length targets)lookup->
 U index=Z.of_nat sourceIndex->U current=Z.of_nat sourceCurrent->
 (sourceIndex<List.length targets)%nat->(sourceCurrent<List.length targets)%nat->
 NoteState m target stack total count targets entries->
 let next:=SourceHoistNoteFold.step sourceIndex sourceCurrent(SourceHoistIndex.get lookup name)targets entries in
 NoteState(noteMemory m index current target stack count(indexResult table key))target stack total
 (noteCount m index current target count(indexResult table key))(fst next)(snd next).
Proof.
 intros Meaning Name Bounded Index Current IndexBound CurrentBound[Geometry Total Targets Stack Count Marks Distinct].
 destruct(AguaLHoistNoteSource.one m table lookup key name index current target stack count total sourceIndex sourceCurrent targets entries
 Meaning Name Bounded Index Current IndexBound CurrentBound Geometry Total Targets Stack Count Marks Distinct)
 as[NextTargets[NextStack[NextCount NextGeometry]]].
 destruct(SourceHoistNoteFold.step_stack sourceIndex sourceCurrent(SourceHoistIndex.get lookup name)targets entries
 (fun chosen Found=>Bounded name chosen Found)Marks Distinct)as[NextMarks NextDistinct].
 constructor;try assumption.
 rewrite SourceHoistNoteFold.step_length;exact Total.
Qed.
Theorem fold graph table lookup index current target stack total sourceIndex sourceCurrent words:
 forall m count targets entries names,
 NameStores graph m->IndexMeaning m table lookup->Forall2(FrontNameMeaning m)words names->
 SourceHoistIndex.Bounded(List.length targets)lookup->
 U index=Z.of_nat sourceIndex->U current=Z.of_nat sourceCurrent->
 (sourceIndex<List.length targets)%nat->(sourceCurrent<List.length targets)%nat->
 NoteState m target stack total count targets entries->
 let physical:=AguaLHoistNotesFold.notes table index current target stack words count m in
 let source:=SourceHoistNoteFold.notes lookup sourceIndex sourceCurrent names targets entries in
 NoteState(snd physical)target stack total(fst physical)(fst source)(snd source).
Proof.
 induction words as[|key words IH];intros m count targets entries names Stores Meaning Names Bounded Index Current IndexBound CurrentBound State.
 - inversion Names;subst;exact State.
 - inversion Names as[|k name keys rest Name Rest];subst.
   pose proof(one m table lookup key name index current target stack count total sourceIndex sourceCurrent targets entries
    Meaning Name Bounded Index Current IndexBound CurrentBound State)as Next.
   pose proof(AguaLHoistNoteFrame.frame m index current target stack count(indexResult table key))as Frame.
   cbn[AguaLHoistNotesFold.notes SourceHoistNoteFold.notes].
   apply IH.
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
End AguaLHoistNotesSource.
Print Assumptions AguaLHoistNotesSource.fold.
