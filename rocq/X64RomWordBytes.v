(** ca_f_rom_name, checker.s lines 181062–181076. The two near error
    branches and the tag dispatch have signed, PC-relative destinations. *)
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
Module X64RomWordBytes.

Definition wordBytes : list Z := [
  72;139;68;36;48; 73;139;151;208;5;0;0; 72;131;250;8; 15;130;121;186;245;255;
  72;131;234;8; 72;57;208; 15;135;108;186;245;255; 73;139;79;24; 72;139;4;1;
  72;137;68;36;56; 72;139;68;36;56; 72;137;68;36;32; 72;131;124;36;8;1;
  15;133;64;2;0;0].
Definition WordImage b m := BytesAt m (romNameOffset b 209) (map B wordBytes).
Definition WordRange i := (209 <= i < 279)%nat.

Lemma word_image_frame b m m' : WordImage b m ->
    (forall i, WordRange i -> m' (romNameOffset b i) = m (romNameOffset b i)) ->
    WordImage b m'.
Proof.
  intros Image Keep i x Cell.
  assert (I : (i < 70)%nat).
  { change (i < List.length (map B wordBytes))%nat.
    apply nth_error_Some. rewrite Cell. discriminate. }
  specialize (Image i x Cell).
  unfold romNameOffset in Image |- *. rewrite offset_add in Image |- *.
  exact (eq_trans (Keep (209+i)%nat ltac:(unfold WordRange; lia)) Image).
Qed.

Definition wordPiece i width :=
  firstn width (skipn (i-209)%nat (map B wordBytes)).
Definition WordRow b i width target op :=
  WordRange i /\ List.length (wordPiece i width) = width /\ (width <= 15)%nat /\
  decodeAt (fun _ => target) (targetName op) (romNameOffset b i)
    (wordPiece i width) = Some (op,width).

Lemma word_piece_loaded b m i width : WordRange i -> WordImage b m ->
  BytesAt m (romNameOffset b i) (wordPiece i width).
Proof.
  intros Range Image. unfold wordPiece. unfold WordImage in Image.
  pose proof (subpiece_loaded _ _ _ (i-209) width Image) as Read.
  unfold romNameOffset in Read. rewrite offset_add in Read.
  unfold WordRange in Range.
  replace (209+(i-209))%nat with i in Read by lia. exact Read.
Qed.

Lemma word_step b n Q d i width target op :
  WordRow b i width target op -> WordImage b (dmem d) ->
  All (resume n Q)
    (interp (fun _ => target) (romNameOffset b (i+width)) op d
      (fun t => Done (State t (romNameOffset b (i+width))))
      (fun a t => Done (State t a))) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros [Range [Size [Width Dec]]] Image Next.
  pose proof (word_piece_loaded b (dmem d) i width Range Image) as Bytes.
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
  split; [unfold WordRange; lia|]; split; [reflexivity|]; split; [lia|reflexivity].

Lemma op_209 b : WordRow b 209 5 (W 0) (Mov64 (Reg RAX) (RM (Mem (slot RSP 48)))).
Proof. literal. Qed.
Lemma op_214 b : WordRow b 214 7 (W 0) (Mov64 (Reg RDX) (RM (Mem (slot R15 1488)))).
Proof. literal. Qed.
Lemma op_221 b : WordRow b 221 4 (W 0) (Cmp (Reg RDX) (Imm 8)).
Proof. literal. Qed.
Lemma op_225 b : WordRow b 225 6 (pinErrorPC b) (JumpIf CB EmptyString).
Proof.
  split; [unfold WordRange; lia|]; split; [reflexivity|]; split; [lia|].
  change ((if X64Words.eqb (add (offset (romNameOffset b 225) 6) (W (-673159))) (pinErrorPC b)
    then Some (JumpIf CB EmptyString,6%nat) else None) = Some (JumpIf CB EmptyString,6%nat)).
  assert (Hit : add (offset (romNameOffset b 225) 6) (W (-673159)) = pinErrorPC b).
  { rewrite X64RomChildBytes.displacement. unfold pinErrorPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma op_231 b : WordRow b 231 4 (W 0) (Bin Sub (Reg RDX) (Imm 8)).
Proof. literal. Qed.
Lemma op_235 b : WordRow b 235 3 (W 0) (Cmp (Reg RAX) (RM (Reg RDX))).
Proof. literal. Qed.
Lemma op_238 b : WordRow b 238 6 (pinErrorPC b) (JumpIf CA EmptyString).
Proof.
  split; [unfold WordRange; lia|]; split; [reflexivity|]; split; [lia|].
  change ((if X64Words.eqb (add (offset (romNameOffset b 238) 6) (W (-673172))) (pinErrorPC b)
    then Some (JumpIf CA EmptyString,6%nat) else None) = Some (JumpIf CA EmptyString,6%nat)).
  assert (Hit : add (offset (romNameOffset b 238) 6) (W (-673172)) = pinErrorPC b).
  { rewrite X64RomChildBytes.displacement. unfold pinErrorPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma op_244 b : WordRow b 244 4 (W 0) (Mov64 (Reg RCX) (RM (Mem (slot R15 24)))).
Proof. literal. Qed.
Lemma op_248 b : WordRow b 248 4 (W 0) (Mov64 (Reg RAX) (RM (Mem (Addr RCX (Some (RAX,Sc1)) 0)))).
Proof. literal. Qed.
Lemma op_252 b : WordRow b 252 5 (W 0) (Mov64 (Mem (slot RSP 56)) (RM (Reg RAX))).
Proof. literal. Qed.
Lemma op_257 b : WordRow b 257 5 (W 0) (Mov64 (Reg RAX) (RM (Mem (slot RSP 56)))).
Proof. literal. Qed.
Lemma op_262 b : WordRow b 262 5 (W 0) (Mov64 (Mem (slot RSP 32)) (RM (Reg RAX))).
Proof. literal. Qed.
Lemma op_267 b : WordRow b 267 6 (W 0) (Cmp (Mem (slot RSP 8)) (Imm 1)).
Proof. literal. Qed.
Lemma op_273 b : WordRow b 273 6 (romNameOffset b 855) (JumpIf CNE EmptyString).
Proof.
  split; [unfold WordRange; lia|]; split; [reflexivity|]; split; [lia|].
  change ((if X64Words.eqb (add (offset (romNameOffset b 273) 6) (W 576)) (romNameOffset b 855)
    then Some (JumpIf CNE EmptyString,6%nat) else None) = Some (JumpIf CNE EmptyString,6%nat)).
  assert (Hit : add (offset (romNameOffset b 273) 6) (W 576) = romNameOffset b 855).
  { rewrite X64RomChildBytes.displacement, rom_name_address. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.

End X64RomWordBytes.
