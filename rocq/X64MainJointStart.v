(** Return a successful size hint of one byte. This is a hint, not
    the length of the stream. It selects a two-byte malloc request
    and permits short reads, a final exact fill, or repeated growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64ELFMapping X64OutputSteps X64OutputFrame X64OutputBytes X64OutputExecution
  X64MainTest32 X64MainDec32 X64MainReadSize X64MainReadFallback X64MainReadMalloc
  X64MainReadEntry X64MainReadChain X64MainReadBytes X64MainReadWitness
  X64MainGrowWitness X64MainReadComplete X64MainJointFrame AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64ELFMapping X64OutputSteps X64OutputFrame X64OutputBytes X64OutputExecution
  X64MainTest32 X64MainDec32 X64MainReadSize X64MainReadFallback X64MainReadMalloc
  X64MainReadEntry X64MainReadChain X64MainReadBytes X64MainReadWitness
  X64MainGrowWitness X64MainReadComplete X64MainJointFrame AguaLPhysicalLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainJointStart.

Definition statReply sp req :=
  answer req (seed (dmem req) (sp+240) (W 1)) (W 0).

Definition statOne b sp : Service := fun src tgt =>
  pc src = site b 2633328 /\
  tgt = State (statReply sp (machine src)) (site b 1499878).

Definition mallocTwo b : Service := fun src tgt =>
  pc src = site b 2633376 /\ U (regs (machine src) RDI) = 2 /\
  tgt = State (setReg (machine src) RAX (arena b)) (site b 1499878).

Local Opaque W U load store.

Lemma one_report f b sp mode path desc :
  StackRoom b sp -> FileAt f 1495782 returnAccept ->
  Reports (statOne b sp) f b sp mode path desc.
Proof.
  intros Stack File req (_ & _ & _ & _ & Pos & _ & _ & Image).
  exists (statReply sp req),(site b 1499878).
  split; [split; reflexivity|]. split.
  - split.
    + exact (seed_frame f b sp req (sp+240)%nat (W 1) (W 0)
        Stack ltac:(lia) Pos Image File).
    + split; [reflexivity|]. split; [reflexivity|].
      exact (seed_local sp (sp+240)%nat (sp+40)%nat (dmem req) (W 1)
        (proj2 (proj2 Stack)) ltac:(lia) ltac:(lia) ltac:(lia)).
  - exists (U (W 1)). exact (seed_read (dmem req) (sp+240)%nat (W 1)).
Qed.

Lemma report_capacity b sp stat reply p size :
  statOne b sp (State stat (site b 2633328)) (State reply p) ->
  load 8 (dmem reply) (address (sp+240)) = Some (U size) ->
  U (wanted (low reply RAX) size) = 2.
Proof.
  intros [_ Event] Read.
  pose proof (f_equal machine Event) as Eq.
  change (reply = statReply sp stat) in Eq. subst reply.
  change (load 8 (seed (dmem stat) (sp+240) (W 1)) (address (sp+240)) = Some (U size)) in Read.
  rewrite seed_read in Read.
  assert (Size : W 1 = size) by (apply U_injective; injection Read as E; exact E).
  rewrite <- Size. change (U (wanted (lo32 (U (W 0))) (W 1)) = 2).
  rewrite (low_word 0 ltac:(lia)).
  unfold wanted, X64Words.S. rewrite (U_W 1). change (U (W 2) = 2).
  rewrite U_W. reflexivity.
Qed.

Lemma two_buffer f b sp mode path desc :
  StackRoom b sp -> 2642696+b+2 <= Z.of_nat sp -> FileAt f 1495782 returnAccept ->
  Buffers (statOne b sp) (mallocTwo b) f b sp mode path desc.
Proof.
  intros (Low & Above & Top) Room File stat reply p size req _ Event Read cap
    (Arg & _ & _ & _ & _ & _ & _ & _ & Image).
  assert (N : U cap = 2) by exact (report_capacity b sp stat reply p size Event Read).
  assert (Start : U (arena b) = 2642696+b).
  { unfold arena. rewrite U_W. apply Z.mod_small. lia. }
  exists (setReg req RAX (arena b)),(site b 1499878). split.
  - split; [reflexivity|]. split; [change (U (regs req RDI) = 2); rewrite Arg; exact N|reflexivity].
  - split.
    + split; [|reflexivity]. split.
      * split; [exact (fresh_ret _ _ _ File Image)|]. split; [reflexivity|].
        split; intros; reflexivity.
      * repeat split; reflexivity.
    + change (2642696+b <= U (arena b) /\ U (arena b) + U cap <= Z.of_nat sp). lia.
Qed.

End X64MainJointStart.
Print Assumptions X64MainJointStart.one_report X64MainJointStart.report_capacity
  X64MainJointStart.two_buffer.
