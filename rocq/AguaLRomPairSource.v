(** The top-level traversals are siblings at depth S k. The first
    recursive suffix runs at k. Re-enter the actual source continuation
    at the result of the first reader, leaving failed reads explicit.
    This does not postulate a result for the initial rom_name call. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLCheckModeProgram
  AguaLCheckLoadedPresize AguaLCheckLoadedIntern AguaLCheckLoadedNames
  AguaCheckerInlinedProgram X64NstrPush X64RomVectorMemory.
Import ListNotations X64Words AguaL AguaLCheckModeProgram AguaLCheckLoadedPresize
  AguaLCheckLoadedIntern AguaLCheckLoadedNames X64NstrPush X64RomVectorMemory.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLRomPairSource.
Local Opaque AguaCheckerInlinedProgram presized nstrPushed afterFirst afterSecond.

Definition resumeReader input pins k r :=
  bodyResult (resume AguaCheckerInlinedProgram k [3%nat;0%nat] storeRest
    (traversalState (W 0) (W 51) (W 1) (presized input pins)) r).

Definition resumeReserved input pins k r :=
  bodyResult (resume AguaCheckerInlinedProgram (Datatypes.S k) [0%nat] afterFirst
    (reservedEntry input pins) (resumeReader input pins k r)).

Definition finishReserved k c h r :=
  bodyResult (resume AguaCheckerInlinedProgram k [0%nat] afterSecond
    (setLoc (State h (localsInit [])) 0 c) (singleton r)).

Definition readerResult (m : mem) := Ok ([W 67108864; W 12],m).

Theorem at_reader input pins k :
  reservedResult input pins (Datatypes.S k) =
    resumeReserved input pins k (oneName k (W 0) (presized input pins)).
Proof.
  unfold reservedResult, firstTraversal. rewrite traversal_step. reflexivity.
Qed.

Lemma failed_reader input pins k e :
  resumeReserved input pins k (Error e) = Error e.
Proof. reflexivity. Qed.

Lemma stored_reader input pins k m :
  bound (W 1) (words m (tier0 128)) = true ->
  resumeReader input pins k (readerResult m) =
    singleton (walkNames k (W 12) (W 50) (W 2) (vectorHeap m)).
Proof.
  intro Checked.
  change (bodyResult (step AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram k)
    storeRest (afterRead (W 0) (W 51) (W 1) [W 67108864;W 12] m)) =
    singleton (walkNames k (W 12) (W 50) (W 2) (vectorHeap m))).
  pose proof (checked_vector k (W 0) (W 51) (W 1) [W 67108864;W 12] m) as Store.
  cbn zeta in Store. rewrite Store, Checked, run_names, resume_cursor. reflexivity.
Qed.

Theorem pair_resume input pins k :
  let m := nstrPushed input pins in
  resumeReserved input pins k (readerResult m) =
    match walkNames k (W 12) (W 50) (W 2) (vectorHeap m) with
    | Error err => Error err
    | Ok (c,h) => finishReserved (Datatypes.S k) c h
        (walkNames (Datatypes.S k) c (W 16) (W 55) h)
    end.
Proof.
  intro m. unfold resumeReserved.
  rewrite (stored_reader input pins k m (proj2 (proj2 (first_room input pins)))).
  destruct (walkNames k (W 12) (W 50) (W 2) (vectorHeap m)) as [[c h]|e]; [|reflexivity].
  rewrite second_call.
  change (bodyResult (step AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram (Datatypes.S k))
    (Seq (Call [0%nat] "rom_names_to" secondArgs) afterSecond)
    (setLoc (State h (localsInit [])) 0 c)) =
    finishReserved (Datatypes.S k) c h (walkNames (Datatypes.S k) c (W 16) (W 55) h)).
  rewrite (call_resume AguaCheckerInlinedProgram (Datatypes.S k) [0%nat] "rom_names_to" secondArgs
    afterSecond (setLoc (State h (localsInit [])) 0 c) [c;W 16;W 55] eq_refl).
  change (heap (setLoc (State h (localsInit [])) 0 c)) with h.
  rewrite run_names. reflexivity.
Qed.

Definition afterReturned input pins k :=
  resumeReserved input pins k (readerResult (nstrPushed input pins)).

Lemma pair_after_success input pins k c h :
  walkNames k (W 12) (W 50) (W 2) (vectorHeap (nstrPushed input pins)) = Ok (c,h) ->
  afterReturned input pins k = finishReserved (Datatypes.S k) c h
    (walkNames (Datatypes.S k) c (W 16) (W 55) h).
Proof.
  intro First. pose proof (pair_resume input pins k) as Pair.
  cbn zeta in Pair. rewrite First in Pair. exact Pair.
Qed.

Lemma second_error k c h e : finishReserved k c h (Error e) = Error e.
Proof. reflexivity. Qed.
Lemma second_success k c h x m :
  finishReserved k c h (Ok (x,m)) =
    bodyResult (step AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram k)
      afterSecond (setLoc (State m (locals (setLoc (State h (localsInit [])) 0 c))) 0 x)).
Proof. reflexivity. Qed.

End AguaLRomPairSource.
Print Assumptions AguaLRomPairSource.at_reader AguaLRomPairSource.failed_reader
  AguaLRomPairSource.pair_resume AguaLRomPairSource.pair_after_success
  AguaLRomPairSource.second_error AguaLRomPairSource.second_success.
