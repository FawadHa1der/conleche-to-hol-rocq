(** The two actual closure-entry stores initialize the single-root source
    worklist and retain the surrounding concrete environment. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import SourceHoistWalk SourceHoistKnowledge SourceHoistTargetBounds SourceHoistMarkLookup SourceHoistStackBounds X64Words AguaL AguaLArenaMemory
 AguaLBceState AguaLPrepFrontWriteMeaning AguaLHoistSourceIndex AguaLHoistIndexWords
 AguaLHoistTargetArray AguaLHoistStackArray AguaLHoistTargetMark AguaLHoistNoteMemory AguaLHoistNoteState
 AguaLHoistFrame AguaLHoistNoteOutside AguaLHoistNoteFrame AguaLHoistExprFrame AguaLHoistExecutionState
 AguaLHoistEnvironment AguaLHoistClosureEntry AguaLArenaMemoLayout.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLBceState AguaLPrepFrontWriteMeaning AguaLHoistSourceIndex AguaLHoistIndexWords
 AguaLHoistTargetArray AguaLHoistStackArray AguaLHoistNoteMemory AguaLHoistNoteState AguaLHoistFrame AguaLHoistNoteOutside
 AguaLHoistExecutionState AguaLHoistEnvironment AguaLHoistClosureEntry AguaLArenaMemoLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistClosureInit.
Local Opaque U W add set64 readWord.
Theorem write_shape m index root target stack sourceIndex sourceRoot:
 U index=Z.of_nat sourceIndex->U root=Z.of_nat sourceRoot->
 entryMemory m index root target stack=noteWrite m target stack(W 0)(W(Z.of_nat sourceRoot))(indexWord sourceIndex).
Proof.
 intros Index Root;assert(Word:root=W(Z.of_nat sourceRoot))by(rewrite <-Root;symmetry;apply W_U).
 unfold entryMemory,noteWrite;rewrite add_zero,Word,(position_word index sourceIndex Index);reflexivity.
Qed.
Theorem state m index root target stack total sourceIndex sourceRoot targets:
 PreparationWorkspace m target stack total->U total=Z.of_nat(List.length targets)->TargetArray m target targets->
 U index=Z.of_nat sourceIndex->U root=Z.of_nat sourceRoot->
 (sourceIndex<List.length targets)%nat->(sourceRoot<List.length targets)%nat->
 NoteState(entryMemory m index root target stack)target stack total(W 1)
 (SourceHoistWalk.mark sourceRoot sourceIndex targets)[sourceRoot].
Proof.
 intros Geometry Total Targets Index Root IndexBound RootBound;rewrite(write_shape m index root target stack sourceIndex sourceRoot Index Root).
 assert(Zero:U(W 0)=0)by reflexivity.
 assert(Room:U(W 0)<U total)by(rewrite Zero,Total;lia).
 constructor.
 - apply note_write_geometry;exact Geometry.
 - rewrite SourceHoistWalk.mark_length;exact Total.
 - exact(AguaLHoistTargetMark.target_mark m target stack total(W 0)sourceRoot sourceIndex targets Geometry Total Room RootBound IndexBound Targets).
 - change(StackArray(noteWrite m target stack(W 0)(W(Z.of_nat sourceRoot))(indexWord sourceIndex))stack([]++[sourceRoot])).
   apply AguaLHoistStackArray.push with(total:=total);try assumption.
   + rewrite Total;lia.
   + intros position value Found;destruct position;discriminate.
 - reflexivity.
 - intros position[Same|Nothing];[subst position|contradiction];exists sourceIndex;apply SourceHoistMarkLookup.mark_at;exact RootBound.
 - constructor;[intro Nothing;contradiction|constructor].
Qed.
Theorem frame m index root target stack:HoistFrame m(entryMemory m index root target stack).
Proof. unfold entryMemory;eapply AguaLHoistFrame.trans;apply AguaLHoistFrame.array_write;lia. Qed.
Theorem outside m index root target stack total:
 PreparationWorkspace m target stack total->0<U total->U root<U total->
 Outside target stack total m(entryMemory m index root target stack).
Proof.
 intros Geometry Positive Root;replace(entryMemory m index root target stack)with(noteWrite m target stack(W 0)root(add index(W 1))).
 - apply AguaLHoistNoteOutside.write with(total:=total);[exact Geometry|exact Positive|exact Root].
 - unfold entryMemory,noteWrite;rewrite add_zero;reflexivity.
Qed.
Theorem control m index root target stack address:
 readWord(entryMemory m index root target stack)(tier0 1)address=readWord m(tier0 1)address.
Proof. unfold entryMemory;repeat rewrite read_word_set64_other by discriminate;reflexivity. Qed.
Theorem ready graph nameTable table seen m index root target stack:
 Ready graph nameTable table seen m->Ready graph nameTable table seen(entryMemory m index root target stack).
Proof.
 intros[Seen[Meaning[Names Graph]]];split.
 - unfold entryMemory;repeat apply AguaLHoistNoteFrame.memo_store;try discriminate;exact Seen.
 - split;[exact Meaning|split].
   + unfold entryMemory;repeat apply AguaLHoistNoteFrame.memo_store;try discriminate;exact Names.
   + apply(AguaLHoistExprFrame.observed graph m);[apply frame|exact Graph].
Qed.
Theorem source_skip index degree edges targets root:
 SourceHoistTargetBounds.TargetBelow(Datatypes.S index)targets->SourceHoistKnowledge.Known targets root->
 SourceHoistWalk.walk index degree edges targets[root]=targets.
Proof.
 intros Below Known;pose proof(proj2(SourceHoistKnowledge.pending_false index targets root Below)Known)as Pending.
 unfold SourceHoistWalk.walk;remember(SourceHoistWalk.measure index degree targets[root])as fuel.
 destruct fuel as[|[|fuel]];cbn[SourceHoistWalk.walkFuel];rewrite ?Pending;reflexivity.
Qed.
End AguaLHoistClosureInit.
Print Assumptions AguaLHoistClosureInit.state.
Print Assumptions AguaLHoistClosureInit.ready.
