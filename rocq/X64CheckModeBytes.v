(** The two ca_f_check blocks on the mode-3 path, checker.s lines
    49888-49894 and 49903-49909. At PIE VA 0x1c242c, file offset 0x1c142c
    in the ELF pinned by X64DeclineBytes, the ranges relative to ca_f_check
    and their SHA256 digests are
    [0,31)  30ebd4c880d6e59f68255ba4d79659fcc3e834b3f39a84ccc1c6c57756b85a24
    [56,89) 3f077aab4df39412783e70c1936dac7cfa98d064b85541dc8f3bfbd13681be6c.
    The byte and label census is in verification/cloud/inspect_x64_check_mode.py.
    All relative transfers check the signed displacement against a concrete
    destination before lowering to X64 labels. Branch decisions, memory
    accesses and register effects are left to the existing scalar interp. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith
  micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckerCallBytes AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckerCallBytes AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CheckModeBytes.

Definition checkHeadBytes : list Z := [
  72;137;224; 73;43;71;8; 72;131;248;16; 15;130;149;196;254;255;
  72;131;236;8; 73;131;191;224;167;0;0;1; 117;25].
Definition checkThreeBytes : list Z := [
  73;131;191;224;167;0;0;3; 117;25; 72;199;199;0;0;0;0;
  73;131;238;1; 15;130;83;196;254;255; 72;131;196;8; 235;50].
Definition checkModePC b i := offset (checkPC b) i.
Definition checkAPC b := W (b + 1844407).
Definition CheckModeImage b m :=
  BytesAt m (checkPC b) (map B checkHeadBytes) /\
  BytesAt m (checkModePC b 56) (map B checkThreeBytes).
Definition CheckModeFits b := 0 <= b /\ b + 1844407 < wordModulus.

Lemma check_mode_start b : checkModePC b 0 = checkPC b.
Proof. apply offset_zero. Qed.
Lemma check_mode_address b i : checkModePC b i = W (b + 1844268 + Z.of_nat i).
Proof. unfold checkModePC, checkPC, offset. now rewrite U_W, W_add_mod. Qed.
Lemma checkModePC_unsigned b i : CheckModeFits b -> (i <= 139)%nat ->
  U (checkModePC b i) = b + 1844268 + Z.of_nat i.
Proof.
  intros [Lo Hi] I. rewrite check_mode_address, U_W. apply Z.mod_small. lia.
Qed.
Lemma checkAPC_unsigned b : CheckModeFits b -> U (checkAPC b) = b + 1844407.
Proof.
  intros [Lo Hi]. unfold checkAPC. rewrite U_W. apply Z.mod_small. lia.
Qed.

Definition checkModeLabels b name :=
  if String.eqb name "ca_exhausted" then exhaustedPC b
  else if String.eqb name ".Lca_check_1E" then checkModePC b 56
  else if String.eqb name ".Lca_check_21E" then checkModePC b 91
  else if String.eqb name "ca_f_check_a" then checkAPC b else W 0.

Definition modeBelow b target :=
  if eqb target (exhaustedPC b) then Some (JumpIf CB "ca_exhausted",6%nat) else None.
Definition modeNotEqual b target :=
  if eqb target (checkModePC b 56) then Some (JumpIf CNE ".Lca_check_1E",2%nat)
  else if eqb target (checkModePC b 91) then Some (JumpIf CNE ".Lca_check_21E",2%nat)
  else None.
Definition modeJump b target :=
  if eqb target (checkAPC b) then Some (Jump "ca_f_check_a",2%nat) else None.
Definition modeDisp32 a b c d :=
  signExtend32 (X64DeclineBytes.littleEndian [a;b;c;d]).

Definition decodeCheckMode b p (xs : list byte) : option (instruction * nat) :=
  match map UB xs with
  | 72 :: 137 :: 224 :: _ => Some (Mov64 (Reg RAX) (RM (Reg RSP)),3%nat)
  | 73 :: 43 :: 71 :: disp :: _ =>
      Some (Bin Sub (Reg RAX) (RM (Mem (slot R15 (signExtend8 disp)))),4%nat)
  | 72 :: 131 :: 248 :: imm :: _ => Some (Cmp (Reg RAX) (Imm (signExtend8 imm)),4%nat)
  | 15 :: 130 :: a :: c :: d :: e :: _ => modeBelow b (W (U p + 6 + modeDisp32 a c d e))
  | 72 :: 131 :: 236 :: imm :: _ =>
      Some (Bin Sub (Reg RSP) (Imm (signExtend8 imm)),4%nat)
  | 73 :: 131 :: 191 :: a :: c :: d :: e :: imm :: _ =>
      Some (Cmp (Mem (slot R15 (modeDisp32 a c d e))) (Imm (signExtend8 imm)),8%nat)
  | 117 :: disp :: _ => modeNotEqual b (W (U p + 2 + signExtend8 disp))
  | 72 :: 199 :: 199 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg RDI) (Imm (modeDisp32 a c d e)),7%nat)
  | 73 :: 131 :: 238 :: imm :: _ =>
      Some (Bin Sub (Reg R14) (Imm (signExtend8 imm)),4%nat)
  | 72 :: 131 :: 196 :: imm :: _ =>
      Some (Bin Add (Reg RSP) (Imm (signExtend8 imm)),4%nat)
  | 235 :: disp :: _ => modeJump b (W (U p + 2 + signExtend8 disp))
  | _ => None
  end.

Definition checkModeFetch b m p :=
  match decodeCheckMode b p (currentBytes m p 8) with
  | Some (op,width) => Some (op,offset p width)
  | None => None
  end.
Definition checkModeExecutable b m := Executable (checkModeLabels b) (checkModeFetch b m).
Fixpoint checkModeRun b (n : nat) (Q : state -> Prop) (s : state) : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k =>
      All (checkModeRun b k Q) (execute (checkModeExecutable b (dmem (machine s))) s)
  end.

(** Splitting the ranges makes it unnecessary to assume mapped bytes
    after either block, even for lookahead by currentBytes. *)
Definition modePiece (i width : nat) :=
  if Nat.ltb i 56 then firstn width (skipn i (map B checkHeadBytes))
  else firstn width (skipn (i-56) (map B checkThreeBytes)).
Lemma subpiece_loaded m p xs i width : BytesAt m p xs ->
  BytesAt m (offset p i) (firstn width (skipn i xs)).
Proof.
  intro Loaded.
  assert (Rest : BytesAt m (offset p i) (skipn i xs)).
  { intros j x Cell. rewrite offset_add. apply Loaded. now rewrite <- nth_error_skipn. }
  rewrite <- (firstn_skipn width (skipn i xs)) in Rest.
  exact (proj1 (bytes_split _ _ _ _ Rest)).
Qed.
Lemma mode_piece_loaded b m i width : CheckModeImage b m ->
  BytesAt m (checkModePC b i) (modePiece i width).
Proof.
  intros [Head Three]. unfold modePiece. destruct (Nat.ltb i 56) eqn:Branch.
  - exact (subpiece_loaded _ _ _ i width Head).
  - apply Nat.ltb_ge in Branch.
    pose proof (subpiece_loaded _ _ _ (i-56)%nat width Three) as Bytes.
    unfold checkModePC in Bytes. rewrite offset_add in Bytes.
    replace (56 + (i-56))%nat with i in Bytes by lia. exact Bytes.
Qed.
Lemma fetch_encoding b m i width op :
  CheckModeImage b m -> List.length (modePiece i width) = width -> (width <= 8)%nat ->
  (forall rest, decodeCheckMode b (checkModePC b i) (modePiece i width ++ rest) =
    Some (op,width)) ->
  checkModeFetch b m (checkModePC b i) = Some (op,checkModePC b (i + width)).
Proof.
  intros Loaded Size Width Decode.
  pose proof (mode_piece_loaded b m i width Loaded) as Bytes.
  destruct (current_prefix 8 _ _ _ Bytes ltac:(rewrite Size; exact Width)) as [rest Window].
  unfold checkModeFetch. rewrite Window, Decode.
  unfold checkModePC. now rewrite offset_add.
Qed.

(** Only the unsigned-address corollaries need CheckModeFits. The decoder
    checks relative transfers using modular word arithmetic. *)
Lemma mode_relative b i n delta :
  W (U (checkModePC b i) + n + delta) =
    W (b + (1844268 + Z.of_nat i + n + delta)).
Proof.
  rewrite check_mode_address, U_W.
  rewrite <- (Z.add_assoc ((b + 1844268 + Z.of_nat i) mod wordModulus) n delta), W_add_mod.
  f_equal. lia.
Qed.
Lemma mode_local b i n delta k :
  Z.of_nat i + n + delta = Z.of_nat k ->
  W (U (checkModePC b i) + n + delta) = checkModePC b k.
Proof. intro Target. rewrite mode_relative, check_mode_address. f_equal. lia. Qed.
Lemma mode_targets_distinct b : eqb (checkModePC b 91) (checkModePC b 56) = false.
Proof.
  apply eqb_false. unfold checkModePC. intro Same.
  pose proof (@offset_injective (checkPC b) 91 56
    ltac:(unfold wordModulus; lia) ltac:(unfold wordModulus; lia) Same) as Equal.
  discriminate Equal.
Qed.

Lemma fetch_0 b m : CheckModeImage b m ->
  checkModeFetch b m (checkModePC b 0) =
    Some (Mov64 (Reg RAX) (RM (Reg RSP)),checkModePC b 3).
Proof.
  intro Loaded. apply fetch_encoding with (width:=3%nat);
    [exact Loaded|reflexivity|lia|intro rest; reflexivity].
Qed.
Lemma fetch_3 b m : CheckModeImage b m ->
  checkModeFetch b m (checkModePC b 3) =
    Some (Bin Sub (Reg RAX) (RM (Mem (slot R15 8))),checkModePC b 7).
Proof.
  intro Loaded. apply fetch_encoding with (width:=4%nat);
    [exact Loaded|reflexivity|lia|intro rest; reflexivity].
Qed.
Lemma fetch_7 b m : CheckModeImage b m ->
  checkModeFetch b m (checkModePC b 7) =
    Some (Cmp (Reg RAX) (Imm 16),checkModePC b 11).
Proof.
  intro Loaded. apply fetch_encoding with (width:=4%nat);
    [exact Loaded|reflexivity|lia|intro rest; reflexivity].
Qed.
Lemma fetch_11 b m : CheckModeImage b m ->
  checkModeFetch b m (checkModePC b 11) =
    Some (JumpIf CB "ca_exhausted",checkModePC b 17).
Proof.
  intro Loaded. apply fetch_encoding with (width:=6%nat);
    [exact Loaded|reflexivity|lia|intro rest].
  change (modeBelow b (W (U (checkModePC b 11) + 6 + (-80747))) =
    Some (JumpIf CB "ca_exhausted",6%nat)).
  rewrite mode_relative.
  change (modeBelow b (exhaustedPC b) = Some (JumpIf CB "ca_exhausted",6%nat)).
  unfold modeBelow. now rewrite eqb_refl.
Qed.
Lemma fetch_17 b m : CheckModeImage b m ->
  checkModeFetch b m (checkModePC b 17) =
    Some (Bin Sub (Reg RSP) (Imm 8),checkModePC b 21).
Proof.
  intro Loaded. apply fetch_encoding with (width:=4%nat);
    [exact Loaded|reflexivity|lia|intro rest; reflexivity].
Qed.
Lemma fetch_21 b m : CheckModeImage b m ->
  checkModeFetch b m (checkModePC b 21) =
    Some (Cmp (Mem (slot R15 42976)) (Imm 1),checkModePC b 29).
Proof.
  intro Loaded. apply fetch_encoding with (width:=8%nat);
    [exact Loaded|reflexivity|lia|intro rest; reflexivity].
Qed.
Lemma fetch_29 b m : CheckModeImage b m ->
  checkModeFetch b m (checkModePC b 29) =
    Some (JumpIf CNE ".Lca_check_1E",checkModePC b 31).
Proof.
  intro Loaded. apply fetch_encoding with (width:=2%nat);
    [exact Loaded|reflexivity|lia|intro rest].
  change (modeNotEqual b (W (U (checkModePC b 29) + 2 + 25)) =
    Some (JumpIf CNE ".Lca_check_1E",2%nat)).
  rewrite (mode_local b 29 2 25 56 eq_refl).
  unfold modeNotEqual. now rewrite eqb_refl.
Qed.
Lemma fetch_56 b m : CheckModeImage b m ->
  checkModeFetch b m (checkModePC b 56) =
    Some (Cmp (Mem (slot R15 42976)) (Imm 3),checkModePC b 64).
Proof.
  intro Loaded. apply fetch_encoding with (width:=8%nat);
    [exact Loaded|reflexivity|lia|intro rest; reflexivity].
Qed.
Lemma fetch_64 b m : CheckModeImage b m ->
  checkModeFetch b m (checkModePC b 64) =
    Some (JumpIf CNE ".Lca_check_21E",checkModePC b 66).
Proof.
  intro Loaded. apply fetch_encoding with (width:=2%nat);
    [exact Loaded|reflexivity|lia|intro rest].
  change (modeNotEqual b (W (U (checkModePC b 64) + 2 + 25)) =
    Some (JumpIf CNE ".Lca_check_21E",2%nat)).
  rewrite (mode_local b 64 2 25 91 eq_refl).
  unfold modeNotEqual. now rewrite mode_targets_distinct, eqb_refl.
Qed.
Lemma fetch_66 b m : CheckModeImage b m ->
  checkModeFetch b m (checkModePC b 66) =
    Some (Mov64 (Reg RDI) (Imm 0),checkModePC b 73).
Proof.
  intro Loaded. apply fetch_encoding with (width:=7%nat);
    [exact Loaded|reflexivity|lia|intro rest; reflexivity].
Qed.
Lemma fetch_73 b m : CheckModeImage b m ->
  checkModeFetch b m (checkModePC b 73) =
    Some (Bin Sub (Reg R14) (Imm 1),checkModePC b 77).
Proof.
  intro Loaded. apply fetch_encoding with (width:=4%nat);
    [exact Loaded|reflexivity|lia|intro rest; reflexivity].
Qed.
Lemma fetch_77 b m : CheckModeImage b m ->
  checkModeFetch b m (checkModePC b 77) =
    Some (JumpIf CB "ca_exhausted",checkModePC b 83).
Proof.
  intro Loaded. apply fetch_encoding with (width:=6%nat);
    [exact Loaded|reflexivity|lia|intro rest].
  change (modeBelow b (W (U (checkModePC b 77) + 6 + (-80813))) =
    Some (JumpIf CB "ca_exhausted",6%nat)).
  rewrite mode_relative.
  change (modeBelow b (exhaustedPC b) = Some (JumpIf CB "ca_exhausted",6%nat)).
  unfold modeBelow. now rewrite eqb_refl.
Qed.
Lemma fetch_83 b m : CheckModeImage b m ->
  checkModeFetch b m (checkModePC b 83) =
    Some (Bin Add (Reg RSP) (Imm 8),checkModePC b 87).
Proof.
  intro Loaded. apply fetch_encoding with (width:=4%nat);
    [exact Loaded|reflexivity|lia|intro rest; reflexivity].
Qed.
Lemma fetch_87 b m : CheckModeImage b m ->
  checkModeFetch b m (checkModePC b 87) =
    Some (Jump "ca_f_check_a",checkModePC b 89).
Proof.
  intro Loaded. apply fetch_encoding with (width:=2%nat);
    [exact Loaded|reflexivity|lia|intro rest].
  change (modeJump b (W (U (checkModePC b 87) + 2 + 50)) =
    Some (Jump "ca_f_check_a",2%nat)).
  rewrite mode_relative.
  change (modeJump b (checkAPC b) = Some (Jump "ca_f_check_a",2%nat)).
  unfold modeJump. now rewrite eqb_refl.
Qed.

(** The successor in a fetch equation is the fallthrough address, even
    for a taken branch. The continuation below lets interp choose the
    successor using the current flags. *)
Lemma check_mode_step b n Q d i j op :
  (CheckModeImage b (dmem d) ->
    checkModeFetch b (dmem d) (checkModePC b i) = Some (op,checkModePC b j)) ->
  CheckModeImage b (dmem d) ->
  All (checkModeRun b n Q)
    (interp (checkModeLabels b) (checkModePC b j) op d
      (fun t => Done (State t (checkModePC b j))) (fun a t => Done (State t a))) ->
  checkModeRun b (Datatypes.S n) Q (State d (checkModePC b i)).
Proof.
  intros Fetch Image Next. cbn [checkModeRun]. unfold execute, checkModeExecutable.
  cbn [fetch machine pc]. rewrite (Fetch Image). exact Next.
Qed.

Definition step_0 b n Q d := check_mode_step b n Q d _ _ _ (fetch_0 b (dmem d)).
Definition step_3 b n Q d := check_mode_step b n Q d _ _ _ (fetch_3 b (dmem d)).
Definition step_7 b n Q d := check_mode_step b n Q d _ _ _ (fetch_7 b (dmem d)).
Definition step_11 b n Q d := check_mode_step b n Q d _ _ _ (fetch_11 b (dmem d)).
Definition step_17 b n Q d := check_mode_step b n Q d _ _ _ (fetch_17 b (dmem d)).
Definition step_21 b n Q d := check_mode_step b n Q d _ _ _ (fetch_21 b (dmem d)).
Definition step_29 b n Q d := check_mode_step b n Q d _ _ _ (fetch_29 b (dmem d)).
Definition step_56 b n Q d := check_mode_step b n Q d _ _ _ (fetch_56 b (dmem d)).
Definition step_64 b n Q d := check_mode_step b n Q d _ _ _ (fetch_64 b (dmem d)).
Definition step_66 b n Q d := check_mode_step b n Q d _ _ _ (fetch_66 b (dmem d)).
Definition step_73 b n Q d := check_mode_step b n Q d _ _ _ (fetch_73 b (dmem d)).
Definition step_77 b n Q d := check_mode_step b n Q d _ _ _ (fetch_77 b (dmem d)).
Definition step_83 b n Q d := check_mode_step b n Q d _ _ _ (fetch_83 b (dmem d)).
Definition step_87 b n Q d := check_mode_step b n Q d _ _ _ (fetch_87 b (dmem d)).

Lemma jump_check_a b n Q d : CheckModeImage b (dmem d) ->
  checkModeRun b n Q (State d (checkAPC b)) ->
  checkModeRun b (Datatypes.S n) Q (State d (checkModePC b 87)).
Proof. intros Image Next. apply (step_87 b n Q d Image). exact Next. Qed.

Print Assumptions check_mode_step.
Print Assumptions jump_check_a.
End X64CheckModeBytes.
