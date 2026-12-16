(** The real six PUSH instructions at main and SUB rsp,328. At main
    entry only the caller PC and ownership of the 48 writable bytes
    are required, not their contents. The result describes precisely
    the bytes restored by X64MainCalleeSaves.restore_tail. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound
  X64MainTail X64MainReturnFrame AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLGenLea AguaLStackFrames AguaLELFCallerStack.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound
  X64MainTail X64MainReturnFrame AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLGenLea AguaLStackFrames AguaLELFCallerStack.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainPrologue.

Definition pushBP := [B 85].
Definition push15 := [B 65; B 87].
Definition push14 := [B 65; B 86].
Definition push13 := [B 65; B 85].
Definition push12 := [B 65; B 84].
Definition pushBX := [B 83].
Definition reserve := [B 72; B 129; B 236; B 72; B 1; B 0; B 0].
Definition prologue := pushBP ++ push15 ++ push14 ++ push13 ++ push12 ++ pushBX ++ reserve.
Definition mainPC bias := W (1498256 + bias).
Definition setupPC bias := W (1498273 + bias).

Lemma prologue_size : List.length prologue = 17%nat.
Proof. reflexivity. Qed.

Local Opaque W U add sub store numericExecute choose.
Lemma below_stack bias sp :
  0 <= bias -> 2642696 + bias <= Z.of_nat sp ->
  Z.of_nat (sp+392) < wordModulus ->
  forall i, (i < List.length prologue)%nat ->
    U (offset (mainPC bias) i) < Z.of_nat sp.
Proof.
  intros Low Image Top i I. rewrite prologue_size in I.
  unfold offset, mainPC. rewrite (U_W (1498256 + bias)),W_add_mod. rewrite U_W,Z.mod_small by lia. lia.
Qed.

Lemma push_address k :
  sub (address (k+8)) (W 8) = address k.
Proof.
  replace (address (k+8)) with (add (address k) (W 8)).
  - apply add_sub_restore.
  - unfold address. rewrite W_add_W. apply (f_equal W). lia.
Qed.

(** The eight bytes written at k are a prefix of the enlarged save area.
    All of the previous save area is strictly above the write. *)
Lemma prepend_saved m k v xs :
  Z.of_nat (k + 8 + List.length xs) < wordModulus ->
  BytesAt m (address (k+8)) xs ->
  BytesAt (store 8 m (address k) (U v)) (address k) (savedWord v ++ xs).
Proof.
  intros Fit Prev i b At.
  assert (Size : List.length (savedWord v) = 8%nat) by reflexivity.
  destruct (Nat.lt_ge_cases i 8) as [Head|Tail].
  - rewrite nth_error_app1 in At by lia. unfold savedWord in At.
    rewrite nth_error_map,nth_error_seq,(proj2 (Nat.ltb_lt i 8) Head) in At.
    change (Some (byteAt i (U v)) = Some b) in At. injection At as Bval. subst b.
    exact (@store_at 8 m (address k) (U v) i Head ltac:(lia)).
  - rewrite nth_error_app2 in At by lia. rewrite Size in At.
    assert (Bound : (i-8 < List.length xs)%nat).
    { apply nth_error_Some. rewrite At. discriminate. }
    rewrite store_word_frame.
    + specialize (Prev _ _ At). rewrite address_offset in Prev |- *.
      now replace (k+i)%nat with (k+8+(i-8))%nat by lia.
    + intros j J Eq. rewrite !address_offset in Eq. apply (f_equal U) in Eq.
      rewrite !address_value in Eq by lia. lia.
Qed.

(** Only the six push slots can change. This preserves code,
    the option literal, the caller's argument vector and the next
    CALL slot under their bytewise disjointness conditions. *)
Definition Outside sp (q : word) :=
  forall n, (sp+336 <= n < sp+384)%nat -> q <> address n.
Definition Retained sp (old new : memory) :=
  forall q, Outside sp q -> new q = old q.

Record Frame (sp : nat) (rs : registers) (target : word) (d : data)
    (p : word) (code : list byte) (k : nat) (xs : list byte) (old : memory) : Prop := {
  source_regs : forall r, r <> RSP -> regs d r = rs r;
  stack_head : regs d RSP = address k;
  stack_end : (k + List.length xs = sp + 384)%nat;
  live_saves : BytesAt (dmem d) (address k) xs;
  caller_word : Incoming sp (dmem d) target;
  writable : Saves (dmem d) sp;
  instructions : BytesAt (dmem d) p code;
  below : forall i, (i < List.length code)%nat -> U (offset p i) < Z.of_nat sp;
  unchanged : Retained sp old (dmem d)
}.

Local Opaque offset.
Local Transparent numericExecute choose.
Lemma push_step sp rs target d p op tail k xs r bits old :
  Z.of_nat (sp+392) < wordModulus -> (sp+336 <= k)%nat ->
  Frame sp rs target d p (op ++ tail) (k+8)%nat xs old ->
  r <> RSP -> (List.length op <= 15)%nat ->
  (forall suffix, numericDecode p (op ++ suffix) =
    Some (Push (RM (Reg r)),List.length op)) ->
  exists next,
    choose (numericExecute (State d p)) bits =
      Some (State next (offset p (List.length op)),bits) /\
    Frame sp rs target next (offset p (List.length op)) tail k (savedWord (rs r) ++ xs) old.
Proof.
  intros Fit Low [Regs Head Size Live Word Owned Code Below Keep] Other Width Decode.
  destruct (bytes_split _ _ _ _ Code) as [Op More].
  destruct (current_prefix 15 _ _ _ Op Width) as [suffix Window].
  assert (Readable : exists x, load 8 (dmem d) (address k) = Some x).
  { apply load_owned. intros i I. rewrite address_offset. apply Owned. lia. }
  destruct Readable as [x Old].
  exists (setReg (setMem d (store 8 (dmem d) (address k) (U (rs r)))) RSP (address k)).
  split.
  - unfold numericExecute. cbn [machine pc]. rewrite Window,Decode.
    cbn [interp readOp]. rewrite readReg64. unfold writeMem.
    rewrite Head,push_address,Old,(Regs r Other). reflexivity.
  - constructor; cbn [regs dmem setMem setReg].
    + intros q Q. rewrite putReg_other by exact Q. exact (Regs q Q).
    + apply putReg_same.
    + rewrite List.app_length. change (k + (8 + List.length xs) = sp + 384)%nat. lia.
    + apply prepend_saved; [lia|exact Live].
    + apply store_below; [exact Fit|lia|exact Word].
    + intros j J. exact (@store_ownership 8 (dmem d) (address k) (U (rs r))
        (address j) (Owned j J)).
    + intros i b At. rewrite store_word_frame; [exact (More _ _ At)|].
      assert (Bound : (i < List.length tail)%nat).
      { apply nth_error_Some. rewrite At. discriminate. }
      intros j J Eq. rewrite offset_add, address_offset in Eq.
      specialize (Below (List.length op+i)%nat ltac:(rewrite List.app_length; lia)).
      rewrite Eq, address_value in Below by lia. lia.
    + intros i I. rewrite offset_add. apply Below. rewrite List.app_length. lia.
    + intros q Disjoint. rewrite store_word_frame; [exact (Keep q Disjoint)|].
      intros i I. rewrite address_offset. apply Disjoint. lia.
Qed.

Definition reserved d :=
  let b := regs d RSP in let a := W 328 in let v := sub b a in
  setReg (setFlags d (subFlags b a v)) RSP v.

Lemma reserve_step p d bits :
  BytesAt (dmem d) p reserve ->
  choose (numericExecute (State d p)) bits = Some (State (reserved d) (offset p 7),bits).
Proof.
  intro Code. destruct (current_prefix 15 _ _ _ Code ltac:(cbn [reserve List.length]; lia))
    as [tail Window].
  assert (Decode : numericDecode p (reserve ++ tail) =
      Some (Bin Sub (Reg RSP) (Imm 328),7%nat)) by reflexivity.
  unfold numericExecute. cbn [machine pc]. rewrite Window,Decode.
  cbn [interp readOp]. rewrite readReg64,writeReg64. reflexivity.
Qed.

Lemma reserve_stack d sp :
  regs d RSP = address (sp+336) -> regs (reserved d) RSP = address (sp+8).
Proof.
  intro SP. change (sub (regs d RSP) (W 328) = address (sp+8)).
  rewrite SP. replace (address (sp+336)) with (add (address (sp+8)) (W 328)).
  - apply add_sub_restore.
  - unfold address. rewrite W_add_W. apply (f_equal W). lia.
Qed.

Local Opaque numericExecute choose.
Local Transparent offset.

Theorem run bias sp target d bits :
  0 <= bias -> 2642696 + bias <= Z.of_nat sp ->
  Z.of_nat (sp+392) < wordModulus ->
  regs d RSP = address (sp+384) ->
  Incoming sp (dmem d) target ->
  Saves (dmem d) sp ->
  BytesAt (dmem d) (mainPC bias) prologue ->
  exists after,
    drive numericExecute 7 (State d (mainPC bias)) bits =
      Some (State after (setupPC bias),bits) /\
    regs after RSP = address (sp+8) /\
    (forall r, r <> RSP -> regs after r = regs d r) /\
    BytesAt (dmem after) (address (sp+336)) (savedWords (regs d)) /\
    Incoming sp (dmem after) target /\
    Retained sp (dmem d) (dmem after).
Proof.
  intros Low Image Top SP Word Room Code.
  assert (S0 : Frame sp (regs d) target d (mainPC bias) prologue (sp+384)%nat [] (dmem d)).
  { constructor; [intros; reflexivity|exact SP|rewrite Nat.add_0_r; reflexivity|
      intros [|i] b At; discriminate|exact Word|exact Room|exact Code|
      exact (below_stack bias sp Low Image Top)|unfold Retained; intros; reflexivity]. }
  unfold prologue in S0.
  replace (sp+384)%nat with (sp+376+8)%nat in S0 by lia.
  destruct (push_step sp (regs d) target _ _ pushBP _ (sp+376)%nat _ RBP bits (dmem d)
    Top ltac:(lia) S0 ltac:(discriminate) ltac:(cbn [pushBP List.length]; lia)
    ltac:(intro; reflexivity)) as (d1 & P1 & S1).
  replace (sp+376)%nat with (sp+368+8)%nat in S1 by lia.
  destruct (push_step sp (regs d) target _ _ push15 _ (sp+368)%nat _ R15 bits (dmem d)
    Top ltac:(lia) S1 ltac:(discriminate) ltac:(cbn [push15 List.length]; lia)
    ltac:(intro; reflexivity)) as (d2 & P2 & S2).
  replace (sp+368)%nat with (sp+360+8)%nat in S2 by lia.
  destruct (push_step sp (regs d) target _ _ push14 _ (sp+360)%nat _ R14 bits (dmem d)
    Top ltac:(lia) S2 ltac:(discriminate) ltac:(cbn [push14 List.length]; lia)
    ltac:(intro; reflexivity)) as (d3 & P3 & S3).
  replace (sp+360)%nat with (sp+352+8)%nat in S3 by lia.
  destruct (push_step sp (regs d) target _ _ push13 _ (sp+352)%nat _ R13 bits (dmem d)
    Top ltac:(lia) S3 ltac:(discriminate) ltac:(cbn [push13 List.length]; lia)
    ltac:(intro; reflexivity)) as (d4 & P4 & S4).
  replace (sp+352)%nat with (sp+344+8)%nat in S4 by lia.
  destruct (push_step sp (regs d) target _ _ push12 _ (sp+344)%nat _ R12 bits (dmem d)
    Top ltac:(lia) S4 ltac:(discriminate) ltac:(cbn [push12 List.length]; lia)
    ltac:(intro; reflexivity)) as (d5 & P5 & S5).
  replace (sp+344)%nat with (sp+336+8)%nat in S5 by lia.
  destruct (push_step sp (regs d) target _ _ pushBX _ (sp+336)%nat _ RBX bits (dmem d)
    Top ltac:(lia) S5 ltac:(discriminate) ltac:(cbn [pushBX List.length]; lia)
    ltac:(intro; reflexivity)) as (d6 & P6 & S6).
  destruct S6 as [Same Head _ Slots Caller _ Tail _ Keep].
  pose proof (reserve_step _ _ bits Tail) as Last.
  assert (Dest : offset (mainPC bias) 17 = setupPC bias).
  { unfold offset,mainPC,setupPC. rewrite U_W,W_add_mod. apply (f_equal W).
    change (1498256 + bias + 17 = 1498273 + bias). lia. }
  exists (reserved d6). split.
  - cbn [drive]. rewrite P1,P2,P3,P4,P5,P6,Last.
    rewrite !offset_add.
    change (Some (State (reserved d6) (offset (mainPC bias) 17),bits) =
      Some (State (reserved d6) (setupPC bias),bits)). now rewrite Dest.
  - split; [exact (reserve_stack d6 sp Head)|]. split.
    + intros r Other. unfold reserved. cbn [regs setFlags setReg].
      rewrite putReg_other by exact Other. exact (Same r Other).
    + exact (conj Slots (conj Caller Keep)).
Qed.

End X64MainPrologue.
Print Assumptions X64MainPrologue.run.
