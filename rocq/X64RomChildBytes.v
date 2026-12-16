(** ca_f_rom_name, lines 181030–181037 and 181232–181233. Read
    both disjoint pieces using the numeric decoder. The guard's JBE
    and the JMP to the epilogue use their signed rel32 displacements. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes X64InternNanonBytes
  X64DecodeChecker X64DecodeCheckerPrefix X64SizedImage X64NumericDecode
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric
  X64CheckAPinBytes X64RomNamesBytes X64RomNameBytes AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes X64InternNanonBytes
  X64DecodeChecker X64DecodeCheckerPrefix X64SizedImage X64NumericDecode
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric
  X64CheckAPinBytes X64RomNamesBytes X64RomNameBytes AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomChildBytes.

Definition childTail : list Z := [72;131;196;112;195].
Definition ChildTail b m := BytesAt m (romNameOffset b 948) (map B childTail).
Definition ChildImage b m := RomNameImage b m /\ ChildTail b m.
Definition ChildRange i := (i < 148 \/ 948 <= i < 953)%nat.

Lemma child_image_frame b m m' : ChildImage b m ->
    (forall i, ChildRange i -> m' (romNameOffset b i) = m (romNameOffset b i)) ->
    ChildImage b m'.
Proof.
  intros [Front Tail] Keep. split; intros i x Cell.
  - assert (I : (i < 148)%nat).
    { change (i < List.length (map B romNameBytes))%nat.
      apply nth_error_Some. rewrite Cell. discriminate. }
    exact (eq_trans (Keep i (or_introl I)) (Front i x Cell)).
  - assert (I : (i < 5)%nat).
    { change (i < List.length (map B childTail))%nat.
      apply nth_error_Some. rewrite Cell. discriminate. }
    unfold romNameOffset. rewrite offset_add.
    specialize (Tail i x Cell). unfold romNameOffset in Tail. rewrite offset_add in Tail.
    exact (eq_trans (Keep (948+i)%nat ltac:(unfold ChildRange; lia)) Tail).
Qed.

Definition piece i width :=
  firstn width (if Nat.ltb i 148 then skipn i (map B romNameBytes)
                else skipn (i-948) (map B childTail)).
Definition Row b i width target op :=
  ChildRange i /\ List.length (piece i width) = width /\ (width <= 15)%nat /\
  decodeAt (fun _ => target) (targetName op) (romNameOffset b i) (piece i width) = Some (op,width).

Lemma piece_loaded b m i width : ChildRange i -> ChildImage b m ->
  BytesAt m (romNameOffset b i) (piece i width).
Proof.
  intros Range [Front Tail]. unfold piece. destruct (Nat.ltb i 148) eqn:LT.
  - exact (subpiece_loaded _ _ _ i width Front).
  - apply Nat.ltb_ge in LT. unfold ChildRange in Range.
    pose proof (subpiece_loaded _ _ _ (i-948) width Tail) as Read.
    unfold romNameOffset in Read. rewrite offset_add in Read.
    replace (948+(i-948))%nat with i in Read by lia. exact Read.
Qed.

Lemma child_step b n Q d i width target op :
  Row b i width target op -> ChildImage b (dmem d) ->
  All (resume n Q)
    (interp (fun _ => target) (romNameOffset b (i+width)) op d
      (fun t => Done (State t (romNameOffset b (i+width))))
      (fun a t => Done (State t a))) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros [Range [Size [Width Dec]]] Image Next.
  pose proof (piece_loaded b (dmem d) i width Range Image) as Bytes.
  destruct (current_prefix 15 _ _ _ Bytes ltac:(rewrite Size; exact Width)) as [rest Window].
  pose proof (proj2 (decodeAt_prefix _ _ _ _ rest _ _ Dec)) as Extend.
  destruct (numeric_decoding _ _ _ _ _ _ Extend) as [Read Target].
  change (All (resume n Q) (numericExecute (State d (romNameOffset b i)))).
  unfold numericExecute. cbn [machine pc].
  rewrite Window, Read, (erase_interp _ _ _ _ _ _ _ _ Target).
  assert (Addr : offset (romNameOffset b i) width = romNameOffset b (i+width)).
  { unfold romNameOffset. apply offset_add. }
  rewrite Addr. exact Next.
Qed.

Lemma displacement b i width z :
  add (offset (romNameOffset b i) width) (W z) =
    W (b + 2436475 + Z.of_nat (i+width) + z).
Proof.
  assert (Step : offset (romNameOffset b i) width = romNameOffset b (i+width)).
  { unfold romNameOffset. apply offset_add. }
  rewrite Step, rom_name_address. unfold add.
  rewrite !U_W, W_add_mod.
  rewrite (Z.add_comm _ (z mod wordModulus)), W_add_mod, (Z.add_comm z). reflexivity.
Qed.

Local Ltac literal :=
  split; [unfold ChildRange; lia|]; split; [reflexivity|]; split; [lia|reflexivity].

Lemma op_79 b : Row b 79 5 (W 0) (Mov64 (Mem (slot RSP 16)) (RM (Reg RAX))).
Proof. literal. Qed.
Lemma op_84 b : Row b 84 10 (W 0) (Mov64 (Reg RAX) (Imm 4294967296)).
Proof. literal. Qed.
Lemma op_94 b : Row b 94 5 (W 0) (Cmp (Reg RAX) (RM (Mem (slot RSP 16)))).
Proof. literal. Qed.
Lemma op_99 b : Row b 99 6 (pinErrorPC b) (JumpIf CBE EmptyString).
Proof.
  split; [unfold ChildRange; lia|]; split; [reflexivity|]; split; [lia|].
  change ((if X64Words.eqb (add (offset (romNameOffset b 99) 6) (W (-673033))) (pinErrorPC b)
    then Some ((JumpIf CBE EmptyString),6%nat) else None) = Some ((JumpIf CBE EmptyString),6%nat)).
  assert (Hit : add (offset (romNameOffset b 99) 6) (W (-673033)) = (pinErrorPC b)).
  { rewrite displacement. unfold pinErrorPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma op_105 b : Row b 105 4 (W 0) (Mov64 (Reg RDI) (RM (Mem (slot RSP 0)))).
Proof. literal. Qed.
Lemma op_109 b : Row b 109 4 (W 0) (Bin Add (Reg RDI) (Imm 1)).
Proof. literal. Qed.
Lemma op_113 b : Row b 113 5 (W 0) (Mov64 (Reg RAX) (RM (Mem (slot RSP 16)))).
Proof. literal. Qed.
Lemma op_118 b : Row b 118 5 (romNameOffset b 948) (Jump EmptyString).
Proof.
  split; [unfold ChildRange; lia|]; split; [reflexivity|]; split; [lia|].
  change ((if X64Words.eqb (add (offset (romNameOffset b 118) 5) (W 825)) (romNameOffset b 948)
    then Some ((Jump EmptyString),5%nat) else None) = Some ((Jump EmptyString),5%nat)).
  assert (Hit : add (offset (romNameOffset b 118) 5) (W 825) = (romNameOffset b 948)).
  { rewrite displacement, rom_name_address. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma op_948 b : Row b 948 4 (W 0) (Bin Add (Reg RSP) (Imm 112)).
Proof. literal. Qed.
Lemma op_952 b : Row b 952 1 (W 0) Ret.
Proof. literal. Qed.

End X64RomChildBytes.
