(** State relation used to turn actual recursive calls into finite semantic
    handle runs. It retains both physical memos and the observed graph. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemoLayout AguaLArenaExprGraph
 AguaLArenaExprMeaningExtension AguaLArenaExprObservation AguaLHoistMemoRelation AguaLHoistSeenMeaning
 AguaLHoistHandleModel AguaLHoistChildrenCalls.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaExprGraph
 AguaLArenaExprMeaningExtension AguaLArenaExprObservation AguaLHoistMemoRelation AguaLHoistSeenMeaning.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistExecutionState.
Definition Ready graph nameTable table seen m:=
 HoistSparseRelation(MemoSchema 75(W 73))m table/\SeenMeaning table seen/\
 HoistSparseRelation(MemoSchema 76(W 75))m nameTable/\ExprObserved graph m.
Definition WalkSound p fuel names levels lists graph nameTable:=
 forall key expression s index current target stack count limit values final table seen accumulated,
 FrontExprMeaning names levels lists graph key expression->Ready graph nameTable table seen(heap s)->
 invoke p(exec p fuel)"hoist_walk"[key;index;current;target;stack;count;limit]s=Ok(values,final)->
 exists finalTable finalSeen finalNames,Ready graph nameTable finalTable finalSeen(heap final)/\
 AguaLHoistHandleModel.Run names graph seen accumulated key finalSeen finalNames.
Theorem sequence p fuel names levels lists graph nameTable:
 WalkSound p fuel names levels lists graph nameTable->
 forall keys first last,AguaLHoistChildrenCalls.Calls p fuel keys first last->
 forall expressions table seen accumulated,
 Forall2(FrontExprMeaning names levels lists graph)keys expressions->Ready graph nameTable table seen first->
 exists finalTable finalSeen finalNames,Ready graph nameTable finalTable finalSeen last/\
 AguaLHoistHandleModel.Runs names graph seen accumulated keys finalSeen finalNames.
Proof.
 intros Sound keys first last Calls;induction Calls as[m|key rest start index current target stack count limit returned middle last Call Tail IH].
 - intros expressions table seen accumulated Meanings State.
   exists table,seen,accumulated;split;[exact State|constructor].
 - intros expressions table seen accumulated Meanings State.
   inversion Meanings as[|k expression ks expressionsTail Meaning Remaining];subst.
   destruct(Sound key expression start index current target stack count limit returned middle table seen accumulated Meaning State Call)
    as[middleTable[middleSeen[middleNames[Middle Run]]]].
   destruct(IH expressionsTail middleTable middleSeen middleNames Remaining Middle)
    as[finalTable[finalSeen[finalNames[Final Runs]]]].
   exists finalTable,finalSeen,finalNames;split;[exact Final|eapply AguaLHoistHandleModel.next;eassumption].
Qed.
End AguaLHoistExecutionState.
Print Assumptions AguaLHoistExecutionState.sequence.
