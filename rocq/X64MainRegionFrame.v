(** Keep the exact last caller and choice stream. The map reply
    writes no arena bytes in this particular model. The following
    setup, hint visits and actual CALL touch only the stack above x. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare X64SetupStoreBytes
  X64ExecutionBound X64ELFMapping X64ELFMainCall X64OutputSteps X64PrintGuard
  X64CallerExecution X64MainLoop X64MainLoopRun X64MainCloseDecode X64MainReadNop
  X64MainReadBytes X64MainGrowWitness X64MainRegionCall X64MainRegionReturn
  X64MainRegionDispatch X64MainRegionInput X64MainJointFrame X64MainJointEnd
  X64MainStreamFrame X64MainBufferedFrame AguaLPhysicalLayout AguaLPhysicalMemory.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64CallHoare X64SetupStoreBytes
  X64ExecutionBound X64ELFMapping X64ELFMainCall X64OutputSteps X64PrintGuard
  X64CallerExecution X64MainLoop X64MainLoopRun X64MainCloseDecode X64MainReadNop
  X64MainReadBytes X64MainGrowWitness X64MainRegionCall X64MainRegionReturn
  X64MainRegionDispatch X64MainRegionInput X64MainJointFrame X64MainJointEnd
  X64MainStreamFrame X64MainBufferedFrame AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainRegionFrame.

Definition placed b input := farPage b (amount input).

Lemma placed_bounds b input :
  2642696+b + regionSize + amount input <= placed b input <=
  2642696+b + regionSize + amount input + 8190.
Proof. exact (far_bounds b (amount input)). Qed.

Lemma placed_page b input : placed b input mod 4096 = 0.
Proof. unfold placed,farPage. apply page_aligned. Qed.

Definition AtCaller f b sp mode input closed pc bits caller tail :=
  let after := skip (skip bits) in
  let hints := skip (skip (skip after)) in
  exists req reply q d first,
    drive readExecute 10 (State closed pc) bits =
      Some (State req (site b 2633344),after) /\
    RegionRequest f b sp mode (used input) (arena b) req /\
    pageMap b sp (amount input) (State req (site b 2633344)) (State reply q) /\
    RegionFrame b sp req reply q /\ regs reply RAX = W (placed b input) /\
    drive readExecute 4 (State reply q) after =
      Some (State d (site b 1498752),after) /\
    drive readExecute 23 (State d (site b 1498752)) after =
      Some (State first (site b 2633440),hints) /\
    Visits (redirect b) b (placed b input) 180 0 d first hints caller tail.

Definition IssuedSerial b sp mode input caller tail entry :=
  drive readExecute 10 (State caller (site b 1498871)) tail =
    Some (State entry (startPC b),tail) /\
  CallArgs b sp mode (used input) (arena b) (W (placed b input)) (returnPC b) entry /\
  dmem entry = store 8 (dmem caller) (address sp) (U (returnPC b)).

(** R8 holds the arena base, R9 the exact unrounded byte count. *)
Lemma issued_page b sp mode input caller tail entry :
  IssuedSerial b sp mode input caller tail entry ->
  U (regs entry R8) mod 4096 = 0 /\ regs entry R9 = W regionSize.
Proof.
  intros (_ & (_ & _ & _ & _ & Base & Size & _) & _).
  split; [rewrite Base; unfold placed,farPage; apply page_word|exact Size].
Qed.

Local Opaque W U store load readExecute closeExecute.

Lemma map_address f b sp mode input req reply q base :
  StackRoom b sp -> placed b input + regionSize <= Z.of_nat sp ->
  Layout b sp (arena b) input base ->
  RegionRequest f b sp mode (used input) (arena b) req ->
  pageMap b sp (amount input) (State req (site b 2633344)) (State reply q) ->
  regs reply RAX = W base ->
  base = placed b input /\ dmem reply = ensure (dmem req) (sp+8).
Proof.
  intros Stack Space (Start & End & _)
    (_ & _ & _ & _ & _ & _ & _ & Ptr & _) [_ Event] Base.
  pose proof Stack as (Low & _ & Top). pose proof (amount_nonneg input).
  pose proof (f_equal machine Event) as Same.
  change (reply = answer req (ensure (dmem req) (sp+8))
    (W (pagePick b (regs req R15) (amount input)))) in Same.
  rewrite Ptr in Same. unfold pagePick in Same. rewrite (arena_value b sp Stack) in Same.
  assert (Near : 2642696+b <= nearPage b) by exact (proj1 (page_bounds _)).
  rewrite (proj2 (Z.leb_gt (nearPage b+regionSize) (2642696+b))
    ltac:(unfold regionSize; lia)) in Same.
  subst reply. split; [|reflexivity].
  change (W (placed b input) = W base) in Base.
  apply (f_equal U) in Base. pose proof (placed_bounds b input). unfold regionSize in *.
  rewrite !U_W, !Z.mod_small in Base by lia. lia.
Qed.

Lemma drive_store f b sp mode input req reply q bits d :
  StackRoom b sp -> RegionCode f ->
  RegionRequest f b sp mode (used input) (arena b) req ->
  RegionFrame b sp req reply q ->
  drive readExecute 4 (State reply q) bits = Some (State d (site b 1498752),bits) ->
  dmem d = store 8 (dmem reply) (address (sp+8)) (U (regs reply RAX)).
Proof.
  intros (Low & Above & Top) (_ & File & _) Args Frame Run.
  destruct (region_return f b sp mode (used input) (arena b) req reply q bits
    Low Above ltac:(lia) File Args Frame) as (actual & Trace & _ & Write).
  rewrite (same_run _ _ _ _ _ _ _ _ _ Run (lift_close _ _ _ _ Trace)). exact Write.
Qed.

Lemma kept_below f b sp mode input d caller :
  StackRoom b sp ->
  LoopInput f b sp mode (used input) (arena b) (W (placed b input)) d ->
  Kept d caller ->
  forall x, (x < sp)%nat -> dmem caller (address x) = dmem d (address x).
Proof.
  intros (_ & _ & Top) (_ & [_ [Pos _]] & _) (_ & _ & _ & Same) x Below.
  apply Same. rewrite Pos. intros i I. rewrite address_offset.
  intro Eq. apply (f_equal U) in Eq. rewrite !address_value in Eq by lia. lia.
Qed.

Theorem region_frame f b sp mode input closed pc bits base entry :
  StackRoom b sp -> placed b input + regionSize <= Z.of_nat sp -> jobs mode < 2 ->
  RegionCode f -> Layout b sp (arena b) input base ->
  RegionPath (pageMap b sp (amount input)) (redirect b)
    f b sp mode (arena b) input closed pc bits base entry ->
  base = placed b input /\
  exists caller tail, AtCaller f b sp mode input closed pc bits caller tail /\
    IssuedSerial b sp mode input caller tail entry /\
    forall x, (x < sp)%nat -> dmem entry (address x) = dmem closed (address x).
Proof.
  intros Stack Space Few File Where Trace.
  unfold RegionPath in Trace. cbn zeta in Trace.
  destruct Trace as (req & reply & q & d & first & final & rest &
    Setup & Args & Stores & Event & Frame & Base & Ret & Start & First & All & Keep & Call & _).
  destruct (map_address _ _ _ _ _ _ _ _ _ Stack Space Where Args Event Base) as [Place Reply].
  subst base.
  pose proof (drive_store _ _ _ _ _ _ _ _ _ _ Stack File Args Frame Ret) as Write.
  pose proof (kept_below _ _ _ _ _ _ _ Stack Start Keep) as Saved.
  unfold Issue in Call. cbn zeta in Call. rewrite (proj2 (Z.ltb_lt _ _) Few) in Call.
  split; [reflexivity|]. exists final,rest. split.
  - unfold AtCaller. cbn zeta. exists req,reply,q,d,first.
    exact (conj Setup (conj Args (conj Event (conj Frame (conj Base
      (conj Ret (conj First All))))))).
  - split; [exact Call|]. intros x Below.
    pose proof (proj2 (proj2 Stack)) as Top.
    destruct Call as (_ & _ & Push).
    rewrite Push, (local_frame sp sp x _ _ Top ltac:(lia)), (Saved x Below), Write.
    rewrite (local_frame sp (sp+8)%nat x _ _ Top ltac:(lia)), Reply.
    rewrite (ensure_frame sp (sp+8)%nat x _ Top ltac:(lia)), Stores.
    unfold regionStores. repeat rewrite (local_frame sp) by lia. reflexivity.
Qed.

End X64MainRegionFrame.
