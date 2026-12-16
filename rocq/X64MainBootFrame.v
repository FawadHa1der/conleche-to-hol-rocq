(** Install the checker and startup image once. Allocate the same blank
    checker region as before, but do not build a second state for the
    fallback. All six saved words come from main's PUSH instructions.
    The argument is a one-byte filename "a", followed by NUL. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64SetupStoreBytes X64ExecutionBound X64NumericExecution X64ELFMapping
  X64OutputSteps X64OutputFrame X64OutputExecution X64MainTail X64MainPrologue
  X64MainReturnFrame X64MainArgv X64MainDec32 X64MainJointFrame
  X64MainStreamFrame X64MainStreamUpper X64MainEntryMemory X64MainEntryUpper
  X64MainBufferedABI AguaLPhysicalLayout AguaLPhysicalMemory AguaLBufferCall.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64SetupStoreBytes X64ExecutionBound X64NumericExecution X64ELFMapping
  X64OutputSteps X64OutputFrame X64OutputExecution X64MainTail X64MainPrologue
  X64MainReturnFrame X64MainArgv X64MainDec32 X64MainJointFrame
  X64MainStreamFrame X64MainStreamUpper X64MainEntryMemory X64MainEntryUpper
  X64MainBufferedABI AguaLPhysicalLayout AguaLPhysicalMemory AguaLBufferCall.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainBootFrame.

Definition Wide sp := Z.of_nat (sp+440) < wordModulus.
Definition filename sp := AguaLPhysicalLayout.address (sp+432).
Definition Name sp (m : memory) :=
  m (filename sp) = Some (B 97) /\ m (AguaLPhysicalLayout.address (sp+433)) = Some (B 0).
Definition ArgumentsAt sp target d :=
  regs d RSP = AguaLPhysicalLayout.address (sp+384) /\ Incoming sp (dmem d) target /\
  Saves (dmem d) sp /\ argc d = 2 /\ regs d RSI = AguaLPhysicalLayout.address (sp+400) /\
  load 8 (dmem d) (AguaLPhysicalLayout.address (sp+408)) = Some (U (filename sp)) /\
  Name sp (dmem d) /\ (exists v, load 8 (dmem d) (AguaLPhysicalLayout.address (sp+40)) = Some v).

Definition launch f b value sp input d :=
  setMem d (origin f b value sp input (dmem d)).

Definition Kept sp (old new : memory) :=
  forall x, (x < sp \/ sp+48 <= x < sp+440)%nat -> new (AguaLPhysicalLayout.address x) = old (AguaLPhysicalLayout.address x).

Local Opaque W U load store origin allocBase allocSize inputAddr numericExecute.

Lemma wide_top sp : Wide sp -> StackTop sp.
Proof. unfold Wide,StackTop. lia. Qed.

Lemma local_kept sp m x v :
  Wide sp -> (sp <= x <= sp+40)%nat -> Kept sp m (store 8 m (AguaLPhysicalLayout.address x) v).
Proof.
  unfold Wide. intros Fit Range y Guard. apply store_outside.
  intros i I. rewrite address_offset. intro Eq. apply (f_equal U) in Eq.
  rewrite !address_value in Eq by lia. lia.
Qed.

Lemma kept_trans sp m n t : Kept sp m n -> Kept sp n t -> Kept sp m t.
Proof. intros A B x At. now rewrite B,A by exact At. Qed.

Lemma kept_name sp m n : Kept sp m n -> Name sp m -> Name sp n.
Proof. unfold Name,filename. intros K H. now rewrite !K by lia. Qed.

Lemma kept_caller sp rs target m n :
  Kept sp m n -> CallerWords sp rs target m -> CallerWords sp rs target n.
Proof.
  intros K H. apply (move_words _ _ _ _ _ H). intros x High.
  apply K. unfold Upper in High. lia.
Qed.

Local Transparent origin.
Lemma stack_bytes f text b value sp input old :
  CheckerFile f text -> Reserve b sp input -> Wide sp ->
  forall x, (sp+8 <= x < sp+440)%nat ->
    origin f b value sp input old (AguaLPhysicalLayout.address x) = old (AguaLPhysicalLayout.address x).
Proof.
  intros Binary Room Fit x Range. unfold Wide in Fit.
  destruct (bounds _ _ _ Room) as (Arena & Buffer & Below).
  pose proof (proj1 Room) as (Low & Above & Top).
  unfold origin. rewrite (installed_outside _ _ _ _ _ _ Binary) by
    (right; rewrite address_value by lia; lia).
  unfold background,blank. rewrite address_value by lia. rewrite Nat2Z.id. cbv zeta.
  rewrite (proj2 (Nat.ltb_ge x (allocBase b input+allocSize)) ltac:(lia)),
    (proj2 (Nat.ltb_ge x (sp+8)) ltac:(lia)).
  now rewrite !Bool.andb_false_r.
Qed.

Lemma caller_slot f text b value sp input old :
  CheckerFile f text -> StackRoom b sp ->
  exists v, load 8 (origin f b value sp input old) (AguaLPhysicalLayout.address sp) = Some v.
Proof.
  intros Binary (_ & Above & Top). apply (proj2 (@load_owned 8 _ _)).
  intros i I. rewrite address_offset. exists (B 0). unfold origin.
  rewrite (installed_outside _ _ _ _ _ _ Binary) by
    (right; rewrite address_value by lia; lia).
  unfold background. apply blank_byte; lia.
Qed.
Local Opaque origin.

Definition Prepared f b value sp input d target after :=
  regs after RSP = AguaLPhysicalLayout.address (sp+8) /\ argc after = 2 /\
  regs after RSI = AguaLPhysicalLayout.address (sp+400) /\
  load 8 (dmem after) (AguaLPhysicalLayout.address (sp+408)) = Some (U (filename sp)) /\
  Name sp (dmem after) /\
  (exists v, load 8 (dmem after) (AguaLPhysicalLayout.address sp) = Some v) /\
  (exists v, load 8 (dmem after) (AguaLPhysicalLayout.address (sp+40)) = Some v) /\
  ImageAt f b (dmem after) /\
  CallerWords sp (regs d) target (dmem after) /\
  (forall x, (x < sp)%nat ->
    dmem after (AguaLPhysicalLayout.address x) = origin f b value sp input (dmem d) (AguaLPhysicalLayout.address x)).

Theorem start f text b value sp input d target bits :
  CheckerFile f text -> FileAt f 1494160 prologue -> Reserve b sp input ->
  Wide sp -> ArgumentsAt sp target d ->
  exists after,
    drive numericExecute 7 (State (launch f b value sp input d) (mainPC b)) bits =
      Some (State after (setupPC b),bits) /\
    Prepared f b value sp input d target after.
Proof.
  intros Binary Code Room Fit (SP & Ret & Free & Count & Argv & Path & File & Slot).
  pose proof (proj1 Room) as (Low & Above & Top).
  set (first := launch f b value sp input d).
  pose proof (stack_bytes f text b value sp input (dmem d) Binary Room Fit) as High.
  pose proof (origin_image f text b value sp input (dmem d) Binary (proj1 Room)) as Image.
  change (ImageAt f b (dmem first)) in Image.
  assert (Word : Incoming sp (dmem first) target).
  { unfold Incoming in *. rewrite <- Ret. apply load_ext. intros i I.
    rewrite address_offset. apply High. lia. }
  assert (SavesAt : Saves (dmem first) sp).
  { intros x At. unfold Owned. change (exists c, origin f b value sp input (dmem d)
      (AguaLPhysicalLayout.address x) = Some c). rewrite High by lia. exact (Free x At). }
  assert (Loaded : BytesAt (dmem first) (mainPC b) prologue).
  { refine (to_bytes f b _ 1498256 1494160 prologue Image Code _).
    intros i I. rewrite prologue_size in I. unfold Offsets. lia. }
  destruct (X64MainPrologue.run b sp target first bits Low Above (wide_top sp Fit)
    SP Word SavesAt Loaded) as (after & Run & Stack & Regs & Saved & Back & Keep).
  exists after. split; [exact Run|]. unfold Wide in Fit.
  assert (Frame : forall x, (x < sp+336 \/ sp+384 <= x < sp+440)%nat ->
    dmem after (AguaLPhysicalLayout.address x) = dmem first (AguaLPhysicalLayout.address x)).
  { intros x At. apply Keep. intros y Y Eq. apply (f_equal U) in Eq.
    rewrite !address_value in Eq by lia. lia. }
  assert (Read : forall x, (sp+8 <= x <= sp+328 \/ sp+384 <= x <= sp+432)%nat ->
    load 8 (dmem after) (AguaLPhysicalLayout.address x) = load 8 (dmem d) (AguaLPhysicalLayout.address x)).
  { intros x At. apply load_ext. intros i I. rewrite address_offset, Frame by lia.
    apply High. lia. }
  split; [exact Stack|]. split.
  - unfold argc. rewrite (Regs RDI ltac:(discriminate)). exact Count.
  - split; [exact (eq_trans (Regs RSI ltac:(discriminate)) Argv)|].
    split; [rewrite Read by lia; exact Path|]. split.
    + unfold Name,filename in *. rewrite !Frame by lia.
      change (origin f b value sp input (dmem d) (AguaLPhysicalLayout.address (sp+432)) = Some (B 97) /\
        origin f b value sp input (dmem d) (AguaLPhysicalLayout.address (sp+433)) = Some (B 0)).
      now rewrite !High by lia.
    + split.
      * destruct (caller_slot f text b value sp input (dmem d) Binary (proj1 Room)) as [v V].
        exists v. rewrite <- V. apply load_ext. intros i I. rewrite address_offset.
        apply Frame. lia.
      * split; [rewrite Read by lia; exact Slot|]. split.
        -- intros a p At. rewrite (Keep (site b a)); [exact (Image a p At)|].
           intros x X Eq. apply (f_equal U) in Eq.
           unfold Offsets in At. rewrite site_value, address_value in Eq by lia. lia.
        -- split; [exact (conj Saved Back)|]. intros x X. apply Frame. lia.
Qed.

End X64MainBootFrame.
Print Assumptions X64MainBootFrame.stack_bytes X64MainBootFrame.caller_slot X64MainBootFrame.start.
