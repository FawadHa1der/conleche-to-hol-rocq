(** Strong actual-walk contract: ordered physical note words, semantic
    references, exact counter and complete memory modulo visited storage. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaExprMeaningExtension
 AguaLHoistExecutionState AguaLHoistHandleModel AguaLHoistDirectWords AguaLHoistSeenOnly AguaLHoistNotesFold.
Import ListNotations X64Words AguaL AguaLArenaExprMeaningExtension
 AguaLHoistExecutionState AguaLHoistDirectWords AguaLHoistSeenOnly AguaLHoistNotesFold.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLHoistWalkNotesState.
Definition WalkNotesSound p fuel names levels lists graph nameTable:=
 forall key expression s index current target stack count limit values final table seen accumulated,
 FrontExprMeaning names levels lists graph key expression->Ready graph nameTable table seen(heap s)->
 invoke p(exec p fuel)"hoist_walk"[key;index;current;target;stack;count;limit]s=Ok(values,final)->
 exists finalTable finalSeen words added,
 Ready graph nameTable finalTable finalSeen(heap final)/\
 AguaLHoistHandleModel.Run names graph seen accumulated key finalSeen(accumulated++added)/\
 Forall2(Decodes names)words added/\
 values=[fst(notes nameTable index current target stack words count(heap s))]/\
 SeenOnly(snd(notes nameTable index current target stack words count(heap s)))(heap final).
End AguaLHoistWalkNotesState.
