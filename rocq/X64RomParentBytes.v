(** ca_f_rom_name immediately after the recursive return. These
    spills and reloads, cursor arithmetic and bounds guards occupy
    offsets 148 through 201. The JA falls through and the JAE lands at +209. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes X64InternNanonBytes
  X64DecodeChecker X64DecodeCheckerPrefix X64SizedImage X64NumericDecode
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric
  X64CheckAPinBytes X64RomNamesBytes X64RomNameBytes X64RomChildBytes AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes X64InternNanonBytes
  X64DecodeChecker X64DecodeCheckerPrefix X64SizedImage X64NumericDecode
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric
  X64CheckAPinBytes X64RomNamesBytes X64RomNameBytes AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomParentBytes.

Definition parentBytes : list Z := [
  72;137;68;36;16; 72;137;124;36;24; 72;139;68;36;24; 72;137;68;36;48;
  72;139;68;36;48; 72;131;192;8; 73;59;135;208;5;0;0; 119;16;
  72;139;68;36;48; 72;131;192;8; 72;59;68;36;48; 115;7].
Definition ParentImage b m := BytesAt m (afterParentCall b) (map B parentBytes).
Definition ParentRange i := (148 <= i < 202)%nat.

Lemma parent_image_frame b m m' : ParentImage b m ->
    (forall i, ParentRange i -> m' (romNameOffset b i) = m (romNameOffset b i)) ->
    ParentImage b m'.
Proof.
  intros Image Keep i x Cell.
  assert (I : (i < 54)%nat).
  { change (i < List.length (map B parentBytes))%nat.
    apply nth_error_Some. rewrite Cell. discriminate. }
  specialize (Image i x Cell).
  unfold afterParentCall, romNameOffset in Image |- *. rewrite offset_add in Image |- *.
  exact (eq_trans (Keep (148+i)%nat ltac:(unfold ParentRange; lia)) Image).
Qed.

Definition parentPiece i width :=
  firstn width (skipn (i-148)%nat (map B parentBytes)).
Definition ParentRow b i width target op :=
  ParentRange i /\ List.length (parentPiece i width) = width /\ (width <= 15)%nat /\
  decodeAt (fun _ => target) (targetName op) (romNameOffset b i)
    (parentPiece i width) = Some (op,width).

Lemma parent_piece_loaded b m i width : ParentRange i -> ParentImage b m ->
  BytesAt m (romNameOffset b i) (parentPiece i width).
Proof.
  intros Range Image. unfold parentPiece. unfold ParentImage in Image.
  pose proof (subpiece_loaded _ _ _ (i-148) width Image) as Read.
  unfold afterParentCall, romNameOffset in Read. rewrite offset_add in Read.
  unfold ParentRange in Range.
  replace (148+(i-148))%nat with i in Read by lia. exact Read.
Qed.

Lemma parent_step b n Q d i width target op :
  ParentRow b i width target op -> ParentImage b (dmem d) ->
  All (resume n Q)
    (interp (fun _ => target) (romNameOffset b (i+width)) op d
      (fun t => Done (State t (romNameOffset b (i+width))))
      (fun a t => Done (State t a))) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros [Range [Size [Width Dec]]] Image Next.
  pose proof (parent_piece_loaded b (dmem d) i width Range Image) as Bytes.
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

Local Ltac literal :=
  split; [unfold ParentRange; lia|]; split; [reflexivity|]; split; [lia|reflexivity].

Lemma op_148 b : ParentRow b 148 5 (W 0) (Mov64 (Mem (slot RSP 16)) (RM (Reg RAX))).
Proof. literal. Qed.
Lemma op_153 b : ParentRow b 153 5 (W 0) (Mov64 (Mem (slot RSP 24)) (RM (Reg RDI))).
Proof. literal. Qed.
Lemma op_158 b : ParentRow b 158 5 (W 0) (Mov64 (Reg RAX) (RM (Mem (slot RSP 24)))).
Proof. literal. Qed.
Lemma op_163 b : ParentRow b 163 5 (W 0) (Mov64 (Mem (slot RSP 48)) (RM (Reg RAX))).
Proof. literal. Qed.
Lemma op_168 b : ParentRow b 168 5 (W 0) (Mov64 (Reg RAX) (RM (Mem (slot RSP 48)))).
Proof. literal. Qed.
Lemma op_173 b : ParentRow b 173 4 (W 0) (Bin Add (Reg RAX) (Imm 8)).
Proof. literal. Qed.
Lemma op_177 b : ParentRow b 177 7 (W 0) (Cmp (Reg RAX) (RM (Mem (slot R15 1488)))).
Proof. literal. Qed.
Lemma op_184 b : ParentRow b 184 2 (romNameOffset b 202) (JumpIf CA EmptyString).
Proof.
  split; [unfold ParentRange; lia|]; split; [reflexivity|]; split; [lia|].
  change ((if X64Words.eqb (add (offset (romNameOffset b 184) 2) (W 16)) (romNameOffset b 202)
    then Some (JumpIf CA EmptyString,2%nat) else None) = Some (JumpIf CA EmptyString,2%nat)).
  assert (Hit : add (offset (romNameOffset b 184) 2) (W 16) = romNameOffset b 202).
  { rewrite X64RomChildBytes.displacement, rom_name_address. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma op_186 b : ParentRow b 186 5 (W 0) (Mov64 (Reg RAX) (RM (Mem (slot RSP 48)))).
Proof. literal. Qed.
Lemma op_191 b : ParentRow b 191 4 (W 0) (Bin Add (Reg RAX) (Imm 8)).
Proof. literal. Qed.
Lemma op_195 b : ParentRow b 195 5 (W 0) (Cmp (Reg RAX) (RM (Mem (slot RSP 48)))).
Proof. literal. Qed.
Lemma op_200 b : ParentRow b 200 2 (romNameOffset b 209) (JumpIf CAE EmptyString).
Proof.
  split; [unfold ParentRange; lia|]; split; [reflexivity|]; split; [lia|].
  change ((if X64Words.eqb (add (offset (romNameOffset b 200) 2) (W 7)) (romNameOffset b 209)
    then Some (JumpIf CAE EmptyString,2%nat) else None) = Some (JumpIf CAE EmptyString,2%nat)).
  assert (Hit : add (offset (romNameOffset b 200) 2) (W 7) = romNameOffset b 209).
  { rewrite X64RomChildBytes.displacement, rom_name_address. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.

End X64RomParentBytes.
