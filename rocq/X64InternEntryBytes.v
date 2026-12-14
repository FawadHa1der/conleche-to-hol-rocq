(** ca_f_intern_reserved_pins through the first CALL of ca_f_rom_names_to.
    checker.s lines 111682–111694, PIE VA [0x206dc8,0x206e0f), file offset
    0x205dc8 in the ELF pinned by X64DeclineBytes. SHA256 of the 71 bytes:
    cdbf672496fae72bbe65846dfe3edbbfa196baf327a4a31f401659a593918021.
    The MOV at the return site is outside this window. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith
  micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes
  X64CheckAPinBytes X64InternCallBytes AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes
  X64CheckAPinBytes X64InternCallBytes AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64InternEntryBytes.

Definition internEntryBytes : list Z := [
  72;137;224; 73;43;71;8; 72;131;248;48; 15;130;249;122;250;255;
  72;131;236;40; 73;131;191;24;10;0;0;71; 15;130;240;122;250;255;
  72;199;199;0;0;0;0; 73;199;192;51;0;0;0; 73;199;193;1;0;0;0;
  73;131;238;1; 15;130;200;122;250;255; 232;37;195;4;0].
Definition InternEntryImage b m := BytesAt m (internPC b) (map B internEntryBytes).
Definition internEntryOffset b i := offset (internPC b) i.
Definition afterRomNamesCall b := internEntryOffset b 71.
Definition romNamesPC b := W (b + 2437428).
Definition InternEntryFits b := 0 <= b /\ b + 2437428 < wordModulus.

Lemma intern_entry_start b : internEntryOffset b 0 = internPC b.
Proof. apply offset_zero. Qed.
Lemma intern_entry_address b i : internEntryOffset b i = W (b + 2125256 + Z.of_nat i).
Proof. unfold internEntryOffset, internPC, offset. now rewrite U_W, W_add_mod. Qed.
Lemma intern_entry_addresses b : InternEntryFits b ->
  U (romNamesPC b) = b + 2437428 /\
  forall i, (i <= 71)%nat -> U (internEntryOffset b i) = b + 2125256 + Z.of_nat i.
Proof.
  intros [Low High]. unfold romNamesPC. rewrite U_W.
  split; [apply Z.mod_small; lia|]. intros i Bound.
  rewrite intern_entry_address, U_W. apply Z.mod_small; lia.
Qed.

Definition internEntryLabels b name :=
  if String.eqb name "ca_error" then pinErrorPC b
  else if String.eqb name "ca_f_rom_names_to" then romNamesPC b
  else checkModeLabels b name.
Definition internEntryTransfer b p width (op : string -> instruction) name delta :=
  if eqb (W (U p + Z.of_nat width + delta)) (internEntryLabels b name)
  then Some (op name,width) else None.

(** Reuse the mode decoder for the stack check, both comparisons, the
    reservation, the first argument and the fuel subtraction. The three
    JB instructions have two destinations. The displacement selects a
    candidate, then the decoder checks the actual PC-relative target. *)
Definition decodeInternEntry b p (xs : list byte) : option (instruction * nat) :=
  match map UB xs with
  | 15 :: 130 :: a :: c :: d :: e :: _ =>
      let delta := modeDisp32 a c d e in
      internEntryTransfer b p 6 (JumpIf CB)
        (if Z.eqb delta (-361744) then "ca_error" else "ca_exhausted") delta
  | 73 :: 199 :: 192 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg R8) (Imm (modeDisp32 a c d e)),7%nat)
  | 73 :: 199 :: 193 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg R9) (Imm (modeDisp32 a c d e)),7%nat)
  | 232 :: a :: c :: d :: e :: _ =>
      internEntryTransfer b p 5 Call "ca_f_rom_names_to" (modeDisp32 a c d e)
  | _ => decodeCheckMode b p xs
  end.

Definition internEntryFetch b m p :=
  match decodeInternEntry b p (currentBytes m p 8) with
  | Some (op,width) => Some (op,offset p width)
  | None => None
  end.
Definition internEntryExecutable b m := Executable (internEntryLabels b) (internEntryFetch b m).
Fixpoint internEntryRun b (n : nat) (Q : state -> Prop) (s : state) : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k => All (internEntryRun b k Q)
      (execute (internEntryExecutable b (dmem (machine s))) s)
  end.

Definition internEntryPiece i width := firstn width (skipn i (map B internEntryBytes)).
Definition InternEntryEncoding b i width op :=
  List.length (internEntryPiece i width) = width /\ (width <= 8)%nat /\
  forall rest, decodeInternEntry b (internEntryOffset b i) (internEntryPiece i width ++ rest) =
    Some (op,width).
Lemma intern_entry_fetch b m i width op :
  InternEntryEncoding b i width op -> InternEntryImage b m ->
  internEntryFetch b m (internEntryOffset b i) = Some (op,internEntryOffset b (i+width)).
Proof.
  intros [Size [Width Decode]] Image.
  assert (Bytes : BytesAt m (internEntryOffset b i) (internEntryPiece i width)).
  { exact (subpiece_loaded _ _ _ i width Image). }
  destruct (current_prefix 8 _ _ _ Bytes ltac:(rewrite Size; exact Width)) as [rest Window].
  unfold internEntryFetch. rewrite Window, Decode. unfold internEntryOffset. now rewrite offset_add.
Qed.
Lemma intern_entry_step b n Q d i width op :
  InternEntryEncoding b i width op -> InternEntryImage b (dmem d) ->
  All (internEntryRun b n Q)
    (interp (internEntryLabels b) (internEntryOffset b (i+width)) op d
      (fun t => Done (State t (internEntryOffset b (i+width)))) (fun a t => Done (State t a))) ->
  internEntryRun b (Datatypes.S n) Q (State d (internEntryOffset b i)).
Proof.
  intros Decode Image Next. cbn [internEntryRun]. unfold execute, internEntryExecutable.
  cbn [fetch machine pc]. rewrite (intern_entry_fetch b _ i width op Decode Image). exact Next.
Qed.

Lemma intern_entry_relative b i n delta :
  W (U (internEntryOffset b i) + n + delta) =
    W (b + (2125256 + Z.of_nat i + n + delta)).
Proof.
  rewrite intern_entry_address, U_W.
  rewrite <- (Z.add_assoc ((b + 2125256 + Z.of_nat i) mod wordModulus) n delta), W_add_mod.
  f_equal. lia.
Qed.
Lemma intern_entry_transfer b i width op name delta :
  W (b + (2125256 + Z.of_nat i + Z.of_nat width + delta)) = internEntryLabels b name ->
  internEntryTransfer b (internEntryOffset b i) width op name delta = Some (op name,width).
Proof. intro At. unfold internEntryTransfer. now rewrite intern_entry_relative, At, eqb_refl. Qed.

Local Ltac intern_entry_prefix := split; [reflexivity|split; [lia|intro rest]].
Local Ltac intern_entry_literal := intern_entry_prefix; reflexivity.
Lemma intern_entry_op_0 b : InternEntryEncoding b 0 3 (Mov64 (Reg RAX) (RM (Reg RSP))).
Proof. intern_entry_literal. Qed.
Lemma intern_entry_op_3 b : InternEntryEncoding b 3 4 (Bin Sub (Reg RAX) (RM (Mem (slot R15 8)))).
Proof. intern_entry_literal. Qed.
Lemma intern_entry_op_7 b : InternEntryEncoding b 7 4 (Cmp (Reg RAX) (Imm 48)).
Proof. intern_entry_literal. Qed.
Lemma intern_entry_op_11 b : InternEntryEncoding b 11 6 (JumpIf CB "ca_exhausted").
Proof.
  intern_entry_prefix.
  exact (intern_entry_transfer b 11 6 (JumpIf CB) "ca_exhausted" (-361735) eq_refl).
Qed.
Lemma intern_entry_op_17 b : InternEntryEncoding b 17 4 (Bin Sub (Reg RSP) (Imm 40)).
Proof. intern_entry_literal. Qed.
Lemma intern_entry_op_21 b : InternEntryEncoding b 21 8 (Cmp (Mem (slot R15 2584)) (Imm 71)).
Proof. intern_entry_literal. Qed.
Lemma intern_entry_op_29 b : InternEntryEncoding b 29 6 (JumpIf CB "ca_error").
Proof.
  intern_entry_prefix.
  exact (intern_entry_transfer b 29 6 (JumpIf CB) "ca_error" (-361744) eq_refl).
Qed.
Lemma intern_entry_op_35 b : InternEntryEncoding b 35 7 (Mov64 (Reg RDI) (Imm 0)).
Proof. intern_entry_literal. Qed.
Lemma intern_entry_op_42 b : InternEntryEncoding b 42 7 (Mov64 (Reg R8) (Imm 51)).
Proof. intern_entry_literal. Qed.
Lemma intern_entry_op_49 b : InternEntryEncoding b 49 7 (Mov64 (Reg R9) (Imm 1)).
Proof. intern_entry_literal. Qed.
Lemma intern_entry_op_56 b : InternEntryEncoding b 56 4 (Bin Sub (Reg R14) (Imm 1)).
Proof. intern_entry_literal. Qed.
Lemma intern_entry_op_60 b : InternEntryEncoding b 60 6 (JumpIf CB "ca_exhausted").
Proof.
  intern_entry_prefix.
  exact (intern_entry_transfer b 60 6 (JumpIf CB) "ca_exhausted" (-361784) eq_refl).
Qed.
Lemma intern_entry_op_66 b : InternEntryEncoding b 66 5 (Call "ca_f_rom_names_to").
Proof.
  intern_entry_prefix.
  exact (intern_entry_transfer b 66 5 Call "ca_f_rom_names_to" 312101 eq_refl).
Qed.

End X64InternEntryBytes.
Print Assumptions X64InternEntryBytes.intern_entry_step.
Print Assumptions X64InternEntryBytes.intern_entry_op_11.
Print Assumptions X64InternEntryBytes.intern_entry_op_29.
Print Assumptions X64InternEntryBytes.intern_entry_op_60.
Print Assumptions X64InternEntryBytes.intern_entry_op_66.
