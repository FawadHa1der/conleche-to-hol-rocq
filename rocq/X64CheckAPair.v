(** Carry the words across the second traversal and list invocation
    while retaining both local and prefix execution equations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64InternCallBytes X64RomNamesHead X64RomNamesRemaining X64NstrPush
  X64RomPairFrame X64RomPairCall X64RomPairRun X64RomLsFrame X64RomLsCall
  X64RomLsRun X64RomLsRestore X64DriverRomPair X64DriverRomLs X64ReservedTrace
  X64RomReturnPair X64CheckAOuter X64CheckACalls X64CheckAReturned AguaL AguaLPhysicalLayout AguaLStatementPost AguaLReservedTail.
Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64InternCallBytes X64RomNamesHead X64RomNamesRemaining X64NstrPush
  X64RomPairFrame X64RomPairCall X64RomPairRun X64RomLsFrame X64RomLsCall
  X64RomLsRun X64RomLsRestore X64DriverRomPair X64DriverRomLs X64ReservedTrace
  X64RomReturnPair X64CheckAOuter X64CheckACalls X64CheckAReturned AguaLPhysicalLayout AguaLStatementPost AguaLReservedTail.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckAPair.
Local Opaque drive numericExecute nstrPushed fullCall secondDepth.

Definition ListContinued b G input pins y bits prefix u rest h d :=
  exists t ticks s last,
    secondWalk d h = AguaL.Ok (regs (machine u) RAX,t) /\
    room t /\ fullCall input pins = tailRun secondDepth t /\
    fullCall input pins = reservedRun secondDepth t /\
    drive numericExecute ticks u rest = Some (s,last) /\
    drive numericExecute (prefix + ticks) y bits = Some (s,last) /\
    ((ticks = 5%nat /\ LsZero b G t (machine u) s) \/
     (ticks = 6%nat /\ LsEntry b G t (machine u) s /\
       exists limit steps final remaining,
         (forall choices, exists n finish tail, (n <= limit)%nat /\
           drive numericExecute n s choices = Some (finish,tail) /\
           LsExit b G t s finish) /\
         (steps <= limit)%nat /\
         drive numericExecute steps s last = Some (final,remaining) /\
         drive numericExecute (ticks + steps) u rest = Some (final,remaining) /\
         drive numericExecute (prefix + ticks + steps) y bits = Some (final,remaining) /\
         LsExit b G t s final /\ LsOutcome b G t s final /\
         (Finished b G input pins s final \/
          exists vs m, lsInline t = AguaL.Ok (vs,m) /\ lsOriginal t = AguaL.Ok (vs,m) /\
            regs (machine final) RAX = hd (W 0) vs /\
            X64CheckAReturned.ThroughZero b G input pins y bits (afterInternCall b)
              (prefix + ticks + steps)%nat final remaining m))).

Theorem through_list b G input pins y bits prefix u rest h d :
  Setup b G -> Distance G (machine u) = 1073741712 -> Slots b G (machine u) ->
  NameSlot (machine u) 5 (afterInternCall b) ->
  U (regs (machine u) R14) <= 4611686018427366514 ->
  ListTrace b G input pins y bits prefix u rest h d ->
  ListContinued b G input pins y bits prefix u rest h d.
Proof.
  intros SetupOk Space Old Slot Bound
    (t & ticks & s & last & Walk & Room & Call & Checked & Trace & Whole & Cases).
  exists t,ticks,s,last. split; [exact Walk|]. split; [exact Room|].
  split; [exact Call|]. split; [exact Checked|]. split; [exact Trace|]. split; [exact Whole|].
  destruct Cases as [Zero|[Ticks [Entry More]]].
  - left. exact Zero.
  - right. split; [exact Ticks|]. split; [exact Entry|].
    destruct More as (limit & steps & final & remaining & All & Short &
      Run & LocalRun & Prior & Exit & Outcome & Restore).
    exists limit,steps,final,remaining. split; [exact All|]. split; [exact Short|].
    split; [exact Run|]. split; [exact LocalRun|]. split; [exact Prior|].
    split; [exact Exit|]. split; [exact Outcome|].
    pose proof (list_entry _ _ _ _ _ SetupOk Space Old Entry) as Pushed.
    exact (resume_slots b G input pins y bits (afterInternCall b) t (machine u) s
      (prefix + ticks + steps)%nat final remaining SetupOk Prior Room Call Bound Slot Pushed Exit Restore).
Qed.

Definition PairContinued b G input pins y bits prefix u rest :=
  exists h ticks s last,
    SourcePair input pins (machine u) h /\
    drive numericExecute ticks u rest = Some (s,last) /\
    drive numericExecute (prefix + ticks) y bits = Some (s,last) /\
    ((ticks = 6%nat /\ X64RomPairCall.SecondZero b G h (machine u) s) \/
     (ticks = 7%nat /\ SecondEntry b G h (machine u) s /\
       exists limit steps final remaining,
         (forall choices, exists n finish tail, (n <= limit)%nat /\
           SecondRun b G input pins h (machine u) s n choices finish tail) /\
         (steps <= limit)%nat /\
         SecondRun b G input pins h (machine u) s steps last final remaining /\
         drive numericExecute (ticks + steps) u rest = Some (final,remaining) /\
         drive numericExecute (prefix + ticks + steps) y bits = Some (final,remaining) /\
         ((PairSuccess b G input pins h (machine u) s final /\
           NameSlot (machine final) 5 (afterInternCall b) /\
           ListContinued b G input pins y bits (prefix + ticks + steps)%nat
             final remaining h (machine u)) \/
          PairStopped b G input pins h (machine u) s final))).

Theorem through_pair b G input pins y bits prefix u rest :
  Setup b G -> ContinueList b G input pins y ->
  Distance G (machine u) = 1073741712 -> Slots b G (machine u) ->
  NameSlot (machine u) 5 (afterInternCall b) ->
  U (regs (machine u) R14) <= 4611686018427366514 ->
  Paired b G input pins y bits prefix u rest ->
  PairContinued b G input pins y bits prefix u rest.
Proof.
  intros SetupOk Continue Space Old Slot Fuel (h & ticks & s & last & Pair & Trace & Whole & Cases).
  exists h,ticks,s,last. split; [exact Pair|]. split; [exact Trace|]. split; [exact Whole|].
  destruct Cases as [Zero|[Ticks [Entry More]]].
  - left. exact Zero.
  - right. split; [exact Ticks|]. split; [exact Entry|].
    destruct More as (limit & steps & final & remaining & All & Short & Run & LocalRun & Total).
    exists limit,steps,final,remaining. split; [exact All|]. split; [exact Short|].
    split; [exact Run|]. split; [exact LocalRun|]. split; [exact Total|].
    destruct Run as [_ [Exit [OK|Stopped]]].
    + left. split; [exact OK|].
      destruct (second_saved _ _ _ _ _ _ _ _ SetupOk Slot Fuel Entry OK) as [Saved Bound].
      split; [exact Saved|].
      pose proof (X64CheckACalls.pair_frame _ _ _ _ _ SetupOk Space Old Entry) as Pushed.
      pose proof (proj1 (proj2 OK)) as Post.
      pose proof (proj1 (proj2 (proj2 OK))) as Dist.
      pose proof (X64CheckACalls.after_return _ _ _ _ SetupOk Pushed Post Dist) as Live.
      exact (through_list b G input pins y bits (prefix+ticks+steps)%nat final remaining
        h (machine u) SetupOk Dist Live Saved Bound (Continue bits (prefix+ticks+steps)%nat final
          remaining h (machine u) s Pair Fuel Total Exit OK)).
    + right. exact Stopped.
Qed.

End X64CheckAPair.
