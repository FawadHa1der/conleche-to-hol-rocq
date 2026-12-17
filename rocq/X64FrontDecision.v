(** The conditional return does not consult R14. A zero counter
    exhausts only on the path that would call prepare_prelude. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64CallHoare
  X64CheckAPinStart X64CheckerCallBytes X64RomNamesHead X64RomBlockOps
  X64NanonResumeNumeric X64ExecutionBound X64NumericExecution X64RomParentSteps
  X64CodeOverlay X64InternalImage X64RomPairFrame X64ReservedRows X64ReservedSlots
  X64ReservedTrace X64FrontCallBytes X64FrontCallFrame X64FrontDecisionBytes X64FrontDecisionSteps X64FrontDecisionFrame AguaLCompilerFuel
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalCallPush AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame.
Import X64Words X64 X64Proofs X64Memory X64CallHoare X64CheckAPinStart
  X64CheckerCallBytes X64RomNamesHead X64RomBlockOps X64NanonResumeNumeric
  X64ExecutionBound X64NumericExecution X64RomParentSteps X64CodeOverlay X64InternalImage
  X64RomPairFrame X64ReservedRows X64ReservedSlots X64ReservedTrace X64FrontCallBytes
  X64FrontCallFrame X64FrontDecisionBytes X64FrontDecisionSteps X64FrontDecisionFrame AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalCallPush AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64FrontDecision.
Local Lemma done (Q : state -> Prop) s : Q s -> resume 0 Q s.
Proof. exact (fun H => H). Qed.
Local Opaque load X64.store resume drive numericExecute.

Definition Transfer b G h d (ticks : nat) s :=
  (frontPass d = false /\ ticks = 7%nat /\ Rejected b G h d s) \/
  (frontPass d = true /\
   ((ticks = 5%nat /\ PrepareZero b G h d s) \/
    (ticks = 6%nat /\ PrepareEntry b G h d s))).

Theorem decide_front b G h u :
  Setup b G -> CallerAt b G (afterFront b) h u ->
  forall bits, exists ticks s rest,
    drive numericExecute ticks u bits = Some (s,rest) /\
    Transfer b G h (machine u) ticks s.
Proof.
  intros [Layout Size _ Apart Low High] [PC Mem Loaded Space Table _] bits.
  pose (d := machine u).
  destruct (check_frame G d Size Space) as [Full [Bounds Room]].
  destruct (spill_result b G h d 1 ltac:(lia) Layout Bounds Mem Apart Loaded)
    as [Own [Memory [Code Keep]]].
  pose proof (decision_slice b _ Low High Loaded) as Before.
  pose proof (decision_slice b _ Low High Code) as Image.
  pose (P := Transfer b G h d).
  destruct (frontPass d) eqn:Decision.
  - destruct (Z.eq_dec (U (regs d R14)) 0) as [Zero|NZ].
    + pose (Q := P 5%nat).
      assert (Stop : Q (State (counted d) (exhaustedPC b))).
      { right. split; [exact Decision|]. left. split; [reflexivity|].
        exact (prepare_zero b G h d Zero Memory Code Keep). }
      assert (Run : resume 5 Q u).
      { refine (resume_at_pc 5 Q u _ PC _).
        eapply (prepare_guard_steps b d 0 Q Before Own Image Decision).
        unfold fuelPC. rewrite Zero. exact (done Q _ Stop). }
      exists 5%nat. exact (runs _ _ _ Run bits).
    + assert (Pos : 0 < U (regs d R14)) by (pose proof (U_range (regs d R14)); lia).
      pose (Q := P 6%nat).
      assert (Enter : Q (preparing b d)).
      { right. split; [exact Decision|]. right. split; [reflexivity|].
        exact (prepare_entry b G h d Layout Apart Bounds Room Space Table Pos Memory Code). }
      assert (Run : resume 6 Q u).
      { refine (resume_at_pc 6 Q u _ PC _).
        exact (prepare_steps b d 0 Q Before Own Image Decision Pos
          (@call_owned G h (counted d) 5 Layout Memory Bounds Room) (done Q _ Enter)). }
      exists 6%nat. exact (runs _ _ _ Run bits).
  - destruct (return_word G h d Layout Full Mem) as [ret Read].
    pose proof (return_slice b _ Low High Code) as Exit.
    pose (Q := P 7%nat).
    assert (Back : Q (State (rejected d) ret)).
    { left. split; [exact Decision|]. split; [reflexivity|].
      exact (rejected_result b G h d ret Layout Full Space Table Read Memory Code Keep). }
    assert (Run : resume 7 Q u).
    { refine (resume_at_pc 7 Q u _ PC _).
      exact (reject_steps b d ret 0 Q Before Own Image Exit Decision
        (decision_keeps d 7 ret ltac:(lia) ltac:(lia) Read) (done Q _ Back)). }
    exists 7%nat. exact (runs _ _ _ Run bits).
Qed.

End X64FrontDecision.
