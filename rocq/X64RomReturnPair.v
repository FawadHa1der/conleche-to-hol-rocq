(** The first traversal's return and the second traversal's return
    release one word each. The intervening spill and call are covered
    by entry_above. Carry the resulting slot into the list invocation,
    preserving the original prefix and every exhaustion alternative. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64InternCallBytes X64RomNamesHead X64RomNamesRemaining X64NstrPush
  X64RomPairFrame X64RomPairCall X64RomPairRun X64RomLsFrame X64RomLsCall
  X64RomLsRun X64RomLsRestore X64DriverRomPair X64DriverRomLs X64ReservedTrace
  X64DriverReservedCalls AguaL AguaLPhysicalLayout AguaLStatementPost AguaLReservedTail.
Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64InternCallBytes X64RomNamesHead X64RomNamesRemaining X64NstrPush
  X64RomPairFrame X64RomPairCall X64RomPairRun X64RomLsFrame X64RomLsCall
  X64RomLsRun X64RomLsRestore X64DriverRomPair X64DriverRomLs X64ReservedTrace
  X64DriverReservedCalls AguaLPhysicalLayout AguaLStatementPost AguaLReservedTail.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomReturnPair.
Local Opaque drive numericExecute nstrPushed fullCall secondDepth.

Lemma restored_fifth b G entry u :
  Setup b G -> NameSlot (machine entry) 6 (afterInternCall b) ->
  TPost G 0 (machine entry) (machine u) -> Distance G (machine u) = 1073741712 ->
  NameSlot (machine u) 5 (afterInternCall b).
Proof.
  intros [Layout Size Table Apart Low High] Old Post Space.
  exact (reserved_slot G (machine entry) (machine u) 5 (afterInternCall b)
    Layout (proj1 (post_bounds G _ Size Space)) Post ltac:(lia) Old).
Qed.

Lemma first_saved b G m z u :
  Setup b G -> NameSlot (machine z) 6 (afterInternCall b) ->
  Success b G m z u ->
  NameSlot (machine u) 5 (afterInternCall b) /\
  U (regs (machine u) R14) <= 4611686018427366514.
Proof.
  intros SetupOk Old [_ [Post [Dist [_ [Fuel _]]]]].
  exact (conj (restored_fifth b G z u SetupOk Old Post Dist) Fuel).
Qed.

Lemma second_saved b G input pins h d entry u :
  Setup b G -> NameSlot d 5 (afterInternCall b) ->
  U (regs d R14) <= 4611686018427366514 ->
  SecondEntry b G h d entry -> PairSuccess b G input pins h d entry u ->
  NameSlot (machine u) 5 (afterInternCall b) /\
  U (regs (machine u) R14) <= 4611686018427366514.
Proof.
  intros SetupOk Old Bound Entry [_ [Post [Dist [_ [Fuel _]]]]].
  pose proof (entry_above _ _ _ _ _ Entry 5%nat (afterInternCall b) ltac:(lia) Old) as Saved.
  split; [exact (restored_fifth b G entry u SetupOk Saved Post Dist)|lia].
Qed.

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
            ThroughZero b G input pins y bits (afterInternCall b)
              (prefix + ticks + steps)%nat final remaining m))).

Theorem through_list b G input pins y bits prefix u rest h d :
  Setup b G -> NameSlot (machine u) 5 (afterInternCall b) ->
  U (regs (machine u) R14) <= 4611686018427366514 ->
  ListTrace b G input pins y bits prefix u rest h d ->
  ListContinued b G input pins y bits prefix u rest h d.
Proof.
  intros SetupOk Slot Bound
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
    exact (resume_list b G input pins y bits (afterInternCall b) t (machine u) s
      (prefix + ticks + steps)%nat final remaining SetupOk Prior Room Call Bound Slot Exit Restore).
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
  NameSlot (machine u) 5 (afterInternCall b) ->
  U (regs (machine u) R14) <= 4611686018427366514 ->
  Paired b G input pins y bits prefix u rest ->
  PairContinued b G input pins y bits prefix u rest.
Proof.
  intros SetupOk Continue Slot Fuel (h & ticks & s & last & Pair & Trace & Whole & Cases).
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
      exact (through_list b G input pins y bits (prefix+ticks+steps)%nat final remaining
        h (machine u) SetupOk Saved Bound (Continue bits (prefix+ticks+steps)%nat final
          remaining h (machine u) s Pair Fuel Total Exit OK)).
    + right. exact Stopped.
Qed.

End X64RomReturnPair.
