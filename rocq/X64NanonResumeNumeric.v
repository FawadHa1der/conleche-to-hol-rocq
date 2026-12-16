(** Fetch the reached suffix of [ca_f_intern_nanon] using the scalar
    decoder, including the two JE displacements, the JB and the CALL.
    Symbol names occur only in the proof of each instruction. Both the
    step function and [drive] read the current machine memory directly. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes X64InternNanonBytes
  X64DecodeChecker X64DecodeCheckerPrefix X64SizedImage X64NumericDecode
  X64ExecutionBound X64NumericExecution AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes X64InternNanonBytes
  X64DecodeChecker X64DecodeCheckerPrefix X64SizedImage X64NumericDecode
  X64ExecutionBound X64NumericExecution AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64NanonResumeNumeric.

Fixpoint resume (n : nat) (Q : state -> Prop) (s : state) {struct n} : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k => All (resume k Q) (numericExecute s)
  end.

Lemma runs n Q : forall s, resume n Q s ->
  forall bits, exists z rest, drive numericExecute n s bits = Some (z,rest) /\ Q z.
Proof.
  induction n as [|n IH]; intros s Run bits.
  - exists s, bits. exact (conj eq_refl Run).
  - destruct (proj1 (choose_spec (resume n Q) (numericExecute s)) Run bits)
      as [t [next [Step Later]]].
    cbn [drive]. rewrite Step. exact (IH t Later next).
Qed.

Definition Decoded b i width op :=
  decodeAt (internNanonLabels b) (targetName op) (internNanonOffset b i)
    (internNanonPiece i width) = Some (op,width).

Lemma resume_step b n Q d i width op :
  InternNanonEncoding b i width op -> Decoded b i width op ->
  InternNanonImage b (dmem d) ->
  All (resume n Q)
    (interp (internNanonLabels b) (internNanonOffset b (i+width)) op d
      (fun t => Done (State t (internNanonOffset b (i+width))))
      (fun a t => Done (State t a))) ->
  resume (Datatypes.S n) Q (State d (internNanonOffset b i)).
Proof.
  intros [Size [Width _]] Dec Image Next.
  assert (Bytes : BytesAt (dmem d) (internNanonOffset b i) (internNanonPiece i width)).
  { exact (subpiece_loaded _ _ _ i width Image). }
  destruct (current_prefix 15 _ _ _ Bytes ltac:(rewrite Size; lia)) as [rest Window].
  unfold Decoded in Dec.
  pose proof (proj2 (decodeAt_prefix _ _ _ _ rest _ _ Dec)) as Extend.
  destruct (numeric_decoding _ _ _ _ _ _ Extend) as [Read Target].
  change (All (resume n Q) (numericExecute (State d (internNanonOffset b i)))).
  unfold numericExecute. cbn [machine pc].
  rewrite Window, Read, (erase_interp _ _ _ _ _ _ _ _ Target).
  assert (Addr : offset (internNanonOffset b i) width = internNanonOffset b (i+width)).
  { unfold internNanonOffset. apply offset_add. }
  rewrite Addr. exact Next.
Qed.

Lemma relative_address b i width z :
  add (offset (internNanonOffset b i) width) (W z) =
    W (b + (2122744 + Z.of_nat i + Z.of_nat width + z)).
Proof.
  unfold add, offset.
  rewrite (U_W (U (internNanonOffset b i) + Z.of_nat width)), (U_W z), W_add_mod.
  rewrite (Z.add_comm _ (z mod wordModulus)), W_add_mod, (Z.add_comm z).
  apply intern_nanon_relative.
Qed.

Lemma decoded_63 b : Decoded b 63 5 (Mov64 (Mem (slot RSP 16)) (RM (Reg RAX))).
Proof. reflexivity. Qed.

Lemma decoded_68 b : Decoded b 68 5 (Mov64 (Mem (slot RSP 24)) (RM (Reg RDI))).
Proof. reflexivity. Qed.

Lemma decoded_73 b : Decoded b 73 5 (Mov64 (Mem (slot RSP 32)) (RM (Reg R8))).
Proof. reflexivity. Qed.

Lemma decoded_78 b : Decoded b 78 5 (Mov64 (Mem (slot RSP 40)) (RM (Reg R9))).
Proof. reflexivity. Qed.

Lemma decoded_83 b : Decoded b 83 6 (Cmp (Mem (slot RSP 16)) (Imm 0)).
Proof. reflexivity. Qed.

Lemma decoded_89 b : Decoded b 89 2 (JumpIf CE ".Lca_intern_nanon_221E").
Proof.
  change ((if X64Words.eqb (add (offset (internNanonOffset b 89) 2) (W 19))
      (internNanonOffset b 110) then Some ((JumpIf CE ".Lca_intern_nanon_221E"),2%nat) else None) =
    Some ((JumpIf CE ".Lca_intern_nanon_221E"),2%nat)).
  assert (Hit : add (offset (internNanonOffset b 89) 2) (W 19) = internNanonOffset b 110).
  { rewrite relative_address, intern_nanon_address. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.

Lemma decoded_110 b : Decoded b 110 7 (Mov64 (Reg RAX) (RM (Mem (slot R15 43080)))).
Proof. reflexivity. Qed.

Lemma decoded_117 b : Decoded b 117 4 (Cmp (Reg RAX) (Imm 0)).
Proof. reflexivity. Qed.

Lemma decoded_121 b : Decoded b 121 2 (JumpIf CE ".Lca_intern_nanon_2221E").
Proof.
  change ((if X64Words.eqb (add (offset (internNanonOffset b 121) 2) (W 124))
      (internNanonOffset b 247) then Some ((JumpIf CE ".Lca_intern_nanon_2221E"),2%nat) else None) =
    Some ((JumpIf CE ".Lca_intern_nanon_2221E"),2%nat)).
  assert (Hit : add (offset (internNanonOffset b 121) 2) (W 124) = internNanonOffset b 247).
  { rewrite relative_address, intern_nanon_address. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.

Lemma decoded_247 b : Decoded b 247 7 (Mov64 (Reg RDI) (Imm 0)).
Proof. reflexivity. Qed.

Lemma decoded_254 b : Decoded b 254 5 (Mov64 (Reg R8) (RM (Mem (slot RSP 32)))).
Proof. reflexivity. Qed.

Lemma decoded_259 b : Decoded b 259 4 (Bin Sub (Reg R14) (Imm 1)).
Proof. reflexivity. Qed.

Lemma decoded_263 b : Decoded b 263 6 (JumpIf CB "ca_exhausted").
Proof.
  change ((if X64Words.eqb (add (offset (internNanonOffset b 263) 6) (W (-359475)))
      (exhaustedPC b) then Some ((JumpIf CB "ca_exhausted"),6%nat) else None) =
    Some ((JumpIf CB "ca_exhausted"),6%nat)).
  assert (Hit : add (offset (internNanonOffset b 263) 6) (W (-359475)) = exhaustedPC b).
  { rewrite relative_address. reflexivity. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.

Lemma decoded_269 b : Decoded b 269 5 (Call "ca_f_nanon_push").
Proof.
  change ((if X64Words.eqb (add (offset (internNanonOffset b 269) 5) (W 126814))
      (nanonPushPC b) then Some ((Call "ca_f_nanon_push"),5%nat) else None) =
    Some ((Call "ca_f_nanon_push"),5%nat)).
  assert (Hit : add (offset (internNanonOffset b 269) 5) (W 126814) = nanonPushPC b).
  { rewrite relative_address. reflexivity. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.

End X64NanonResumeNumeric.
