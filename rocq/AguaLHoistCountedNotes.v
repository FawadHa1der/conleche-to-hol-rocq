(** Actual count-threaded child calls compose their ordered note effects.
    Intermediate visited writes are moved across the note fold by congruence. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaExprMeaningExtension
 AguaLHoistPairTrace AguaLHoistExecutionState AguaLHoistHandleModel AguaLHoistKeyGroups
 AguaLHoistCountedCalls AguaLHoistDirectWords AguaLHoistSeenOnly AguaLHoistNotesFold AguaLHoistNotesCongruence AguaLHoistWalkNotesState.
Import ListNotations X64Words AguaL AguaLArenaExprMeaningExtension AguaLHoistPairTrace
 AguaLHoistExecutionState AguaLHoistDirectWords AguaLHoistSeenOnly AguaLHoistNotesFold AguaLHoistWalkNotesState.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLHoistCountedNotes.
Theorem sequence p fuel names levels lists graph nameTable index current target stack limit:
 WalkNotesSound p fuel names levels lists graph nameTable->
 forall keys count first finalCount last,
 AguaLHoistCountedCalls.Calls p fuel index current target stack limit keys count first finalCount last->
 forall expressions table seen accumulated,
 Forall2(FrontExprMeaning names levels lists graph)keys expressions->Ready graph nameTable table seen first->
 exists finalTable finalSeen words added,
 Ready graph nameTable finalTable finalSeen last/\
 AguaLHoistHandleModel.Runs names graph seen accumulated keys finalSeen(accumulated++added)/\
 Forall2(Decodes names)words added/\
 finalCount=fst(notes nameTable index current target stack words count first)/\
 SeenOnly(snd(notes nameTable index current target stack words count first))last.
Proof.
 intros Sound keys count first finalCount last Trace;
 induction Trace as[count m|key rest count start returned middle finalCount last Call Tail IH].
 - intros expressions table seen accumulated Meanings State;exists table,seen,[],[].
   rewrite app_nil_r;split;[exact State|split;[constructor|split;[constructor|split;[reflexivity|apply AguaLHoistSeenOnly.refl]]]].
 - intros expressions table seen accumulated Meanings State.
   inversion Meanings as[|k expression ks expressionTail Meaning Remaining];subst.
   destruct(Sound key expression start index current target stack count limit returned middle table seen accumulated Meaning State Call)
   as[middleTable[middleSeen[firstWords[firstNames[Middle[FirstRun[FirstDecoded[Values FirstFrame]]]]]]]].
   destruct(notes nameTable index current target stack firstWords count(heap start))as[nextCount nextMemory]eqn:FirstNotes.
   cbn[fst snd]in Values,FirstFrame;subst returned.
   destruct(IH expressionTail middleTable middleSeen(accumulated++firstNames)Remaining Middle)
   as[finalTable[finalSeen[restWords[restNames[Last[RestRun[RestDecoded[Count RestFrame]]]]]]]].
   cbn[walkCount hd]in Count,RestFrame.
   destruct(AguaLHoistNotesCongruence.ordered nameTable index current target stack restWords nextCount nextMemory(heap middle)FirstFrame)
   as[SameCount SameMemory].
   exists finalTable,finalSeen,(firstWords++restWords),(firstNames++restNames);split;[exact Last|split].
   + rewrite app_assoc;eapply AguaLHoistHandleModel.next;[exact FirstRun|exact RestRun].
   + split;[apply AguaLHoistKeyGroups.relation_append;assumption|].
     rewrite AguaLHoistNotesFold.append,FirstNotes;cbn[fst snd];split.
     * rewrite <-SameCount;exact Count.
     * exact(AguaLHoistSeenOnly.trans _ _ _ SameMemory RestFrame).
Qed.
End AguaLHoistCountedNotes.
Print Assumptions AguaLHoistCountedNotes.sequence.
