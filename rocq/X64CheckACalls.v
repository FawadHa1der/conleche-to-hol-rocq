(** The two unguarded and three guarded siblings spill below check_a
    and push one return word. Their TPost frames start at actual entry. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames X64FullFrame X64CallHoare
  X64CheckAPinStart X64PresizeFrame X64RomPairBytes X64RomPairFrame X64RomLsBytes
  X64RomLsFrame X64ReservedSlots X64ReservedEntry X64ReservedRestore X64ReservedTrace
  X64ExecutionBound X64NumericExecution X64CheckAOuter
  AguaLPhysicalLayout AguaLStackOwnership AguaLStatementPost.
Import X64Words X64 X64Memory X64Frames X64FullFrame X64CallHoare
  X64CheckAPinStart X64PresizeFrame X64RomPairBytes X64RomPairFrame X64RomLsBytes
  X64RomLsFrame X64ReservedSlots X64ReservedEntry X64ReservedRestore X64ReservedTrace
  X64ExecutionBound X64NumericExecution X64CheckAOuter
  AguaLPhysicalLayout AguaLStackOwnership AguaLStatementPost.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckACalls.
Local Opaque drive numericExecute load X64.store.

Lemma spill_call b G d j t ret :
  Setup b G -> (j < 5)%nat -> Distance G d = 1073741712 -> Slots b G d ->
  regs t RSP = regs d RSP -> dmem t = dmem (slotSaved d j) ->
  Slots b G (callState t ret).
Proof.
  intros SetupOk J Space Old SP Mem. unfold Distance in Space.
  refine (bytes b G d _ (su_layout _ _ SetupOk) (su_size _ _ SetupOk) Old _).
  intros q _ Above. rewrite (full_memory (call_effects t ret)).
  - rewrite Mem. unfold slotSaved. apply pin_write_outside. apply below_at. lia.
  - apply below_word. unfold callSP. rewrite SP, subtract_small by lia. lia.
Qed.

Lemma pair_frame b G m d s :
  Setup b G -> Distance G d = 1073741712 -> Slots b G d ->
  SecondEntry b G m d s -> Slots b G (machine s).
Proof.
  intros SetupOk Space Old Entry. rewrite (entry_state _ _ _ _ _ Entry).
  exact (spill_call b G d 0 (pairBurn d) (afterPair b)
    SetupOk ltac:(lia) Space Old eq_refl eq_refl).
Qed.

Lemma list_entry b G m d s :
  Setup b G -> Distance G d = 1073741712 -> Slots b G d ->
  LsEntry b G m d s -> Slots b G (machine s).
Proof.
  intros SetupOk Space Old Entry. rewrite (ls_state _ _ _ _ _ Entry).
  exact (spill_call b G d 0 (lsBurn d) (afterLs b)
    SetupOk ltac:(lia) Space Old eq_refl eq_refl).
Qed.

Lemma guarded_frame b G m j reload dest ret d s :
  Setup b G -> (j < 5)%nat -> Distance G d = 1073741712 -> Slots b G d ->
  ReservedEntry b G m j reload dest ret d s -> Slots b G (machine s).
Proof.
  intros SetupOk J Space Old Entry. rewrite (re_state _ _ _ _ _ _ _ _ _ Entry).
  refine (spill_call b G d j (fuelChecked d j reload) ret SetupOk J Space Old _ _);
    destruct reload; reflexivity.
Qed.

Lemma after_return b G d u :
  Setup b G -> Slots b G d -> TPost G 0 d u ->
  Distance G u = 1073741712 -> Slots b G u.
Proof.
  intros SetupOk Old Post Dist.
  exact (post b G 0 d u (su_layout _ _ SetupOk) (su_size _ _ SetupOk) Old Post ltac:(lia)).
Qed.

(** The mapped trace has an existential entry state. Recover the entry
    and exit on this very trace without changing any of its choices. *)
Theorem carry_leg b G input pins y bits j reload dest ret f fd k
    (P Q : ResumeAt) prefix u rest h :
  Setup b G -> (j < 5)%nat -> Distance G (machine u) = 1073741712 ->
  Slots b G (machine u) ->
  (forall n v last m, Distance G (machine v) = 1073741712 ->
     Slots b G (machine v) -> P n v last m -> Q n v last m) ->
  Leg b G input pins y bits j reload dest ret f fd k P prefix u rest h ->
  Leg b G input pins y bits j reload dest ret f fd k Q prefix u rest h.
Proof.
  intros SetupOk J Space Old Next (ticks & s & last & Trace & Whole & Cases).
  exists ticks,s,last. split; [exact Trace|]. split; [exact Whole|].
  destruct Cases as [Reject|[Exhaust|[Ticks [Entry More]]]].
  - left. exact Reject.
  - right. left. exact Exhaust.
  - right. right. split; [exact Ticks|]. split; [exact Entry|].
    destruct More as (limit & steps & final & remaining & All & Short & Run & Total &
      Exit & Outcome & Branch).
    exists limit,steps,final,remaining. split; [exact All|]. split; [exact Short|].
    split; [exact Run|]. split; [exact Total|]. split; [exact Exit|]. split; [exact Outcome|].
    destruct Branch as [Stop|(vs & m & Val & Original & Reg & Restored & Continue)].
    + left. exact Stop.
    + right. exists vs,m. split; [exact Val|]. split; [exact Original|].
      split; [exact Reg|]. split; [exact Restored|].
      destruct Restored as [_ [Post Frame]].
      pose proof (rr_space _ _ _ _ Frame) as Dist.
      pose proof (guarded_frame _ _ _ _ _ _ _ _ _ SetupOk J Space Old Entry) as At.
      exact (Next _ _ _ _ Dist (X64CheckACalls.after_return _ _ _ _ SetupOk At Post Dist) Continue).
Qed.

End X64CheckACalls.
