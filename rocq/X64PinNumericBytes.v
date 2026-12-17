(** Numeric decoding for all 30 instructions of the 177-byte pin block.
    [PinCode] checks both decoders and excludes undefined flag choices.
    Both fetches in [pin_pair_step] use the current machine memory. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64CheckerCallBytes X64CheckModeBytes X64CheckACapBytes X64CheckAPinBytes
  X64DecodeChecker X64SizedImage X64GuardNumericBytes X64StoreNumericBytes
  X64StoreNumericSplit X64MatchedSegment AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64CheckerCallBytes X64CheckModeBytes X64CheckACapBytes X64CheckAPinBytes
  X64DecodeChecker X64SizedImage X64GuardNumericBytes X64StoreNumericBytes
  X64StoreNumericSplit X64MatchedSegment AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PinNumericBytes.

Definition pinTick b s := execute (pinExecutable b (dmem (machine s))) s.
Definition PinPath b := Lockstep (pinTick b) b.
Definition pin_post_bits b := drive_post (pinTick b) (pinRun b)
  (fun _ _ H => H) (fun _ _ _ H => H).

Definition PinCode b i width op :=
  (i < 177)%nat /\ PinEncoding b i width op /\
  decodeAt (pinLabels b) (targetName op) (pinOffset b i) (pinPiece i width) =
    Some (op,width) /\
  forall d, Fixed (EffectAt (pinLabels b) (pinOffset b i) (pinOffset b (i+width)) op d).

Lemma pin_pair_step b n Q d i width op :
  PinCode b i width op -> PinFits b -> PinImage b (dmem d) ->
  All (PinPath b n Q)
    (interp (pinLabels b) (pinOffset b (i+width)) op d
      (fun t => Done (State t (pinOffset b (i+width)))) (fun a t => Done (State t a))) ->
  PinPath b (Datatypes.S n) Q (State d (pinOffset b i)).
Proof.
  intros [I [Encoding [Full Stable]]] [Lo Hi] Image Next.
  pose proof (pin_fetch b _ i width op Encoding Image) as Fetch.
  destruct Encoding as [Size [Width Decode]].
  eapply locked_step with (next := pinOffset b (i+width)) (op := op)
    (symbols := pinLabels b) (width := width) (xs := pinPiece i width);
    [|exact (subpiece_loaded _ _ _ i width Image)|exact Size|lia| |
     exact Full| |exact (Stable d)|exact Next].
  - unfold InText. rewrite pin_address, U_W, Z.mod_small by lia. lia.
  - unfold pinOffset. apply offset_add.
  - unfold pinTick, execute, pinExecutable. cbn [fetch machine pc].
    rewrite Fetch. reflexivity.
Qed.

Local Lemma transferred b i width f name delta :
  pinTransfer b (pinOffset b i) width f name delta = Some (f name,width) ->
  (if eqb (add (offset (pinOffset b i) width) (W delta)) (pinLabels b name)
   then Some (f name,width) else None) = Some (f name,width).
Proof.
  unfold pinTransfer. intro H.
  exact (@eq_ind_r word (W (U (pinOffset b i) + Z.of_nat width + delta))
    (fun p => (if eqb p (pinLabels b name) then Some (f name,width) else None)
       = Some (f name,width))
    H (add (offset (pinOffset b i) width) (W delta))
    (X64MatchedSegment.relative_address (pinOffset b i) width delta)).
Qed.

Local Lemma fixed_byte labels p next r a d :
  Fixed (EffectAt labels p next (MovZX8 r a) d).
Proof.
  unfold EffectAt. cbn [interp]. unfold readMem.
  destruct (load 1 (dmem d) (addr d a)); exact I.
Qed.

Local Lemma fixed_store d a v p :
  Fixed (writeMem 8 d a v (fun t => Done (State t p))).
Proof. unfold writeMem. destruct (load 8 (dmem d) a); exact I. Qed.

Local Ltac pin_code enc := split; [lia|split; [exact enc|split; [|intro d]]].
Local Ltac pin_read :=
  unfold EffectAt; cbn [interp readOp readRM]; apply stable_read; intro v; exact I.
Local Ltac pin_write :=
  unfold EffectAt; cbn [interp readOp readRM writeRM]; apply stable_write.

Lemma pin_code_0 b : PinCode b 0 5 (Mov64 (Mem (slot RSP 16)) (RM (Reg RAX))).
Proof.
  pin_code (pin_op_0 b).
  - reflexivity.
  - pin_write.
Qed.

Lemma pin_code_5 b : PinCode b 5 9 (Mov64 (Mem (slot RSP 40)) (Imm 0)).
Proof.
  pin_code (pin_op_5 b).
  - reflexivity.
  - pin_write.
Qed.

Lemma pin_code_14 b : PinCode b 14 9 (Mov64 (Mem (slot RSP 40)) (Imm 0)).
Proof.
  pin_code (pin_op_14 b).
  - reflexivity.
  - pin_write.
Qed.

Lemma pin_code_23 b : PinCode b 23 9 (Mov64 (Mem (slot RSP 40)) (Imm 0)).
Proof.
  pin_code (pin_op_23 b).
  - reflexivity.
  - pin_write.
Qed.

Lemma pin_code_32 b : PinCode b 32 9 (Mov64 (Mem (slot RSP 40)) (Imm 0)).
Proof.
  pin_code (pin_op_32 b).
  - reflexivity.
  - pin_write.
Qed.

Lemma pin_code_41 b : PinCode b 41 11 (Cmp (Mem (slot R15 1488)) (Imm 21375)).
Proof.
  pin_code (pin_op_41 b).
  - reflexivity.
  - pin_read.
Qed.

Lemma pin_code_52 b : PinCode b 52 2 (JumpIf CAE ".Lca_check_a_2122E").
Proof.
  pin_code (pin_op_52 b).
  - exact (transferred b 52 2 (JumpIf CAE) ".Lca_check_a_2122E" 7
      (pin_local b 52 2 (JumpIf CAE) ".Lca_check_a_2122E" 7 61 eq_refl eq_refl)).
  - apply stable_branch.
Qed.

Lemma pin_code_54 b : PinCode b 54 5 (Jump "ca_error").
Proof.
  pin_code (pin_op_54 b).
  - exact (transferred b 54 5 Jump "ca_error" (-80961)
      (pin_transfer b 54 5 Jump "ca_error" (-80961) eq_refl)).
  - exact I.
Qed.

Lemma pin_code_59 b : PinCode b 59 2 (Jump ".Lca_check_a_2122X").
Proof.
  pin_code (pin_op_59 b).
  - exact (transferred b 59 2 Jump ".Lca_check_a_2122X" 101
      (pin_local b 59 2 Jump ".Lca_check_a_2122X" 101 162 eq_refl eq_refl)).
  - exact I.
Qed.

Lemma pin_code_61 b : PinCode b 61 9 (Cmp (Mem (slot RSP 40)) (Imm 21375)).
Proof.
  pin_code (pin_op_61 b).
  - reflexivity.
  - pin_read.
Qed.

Lemma pin_code_70 b : PinCode b 70 2 (JumpIf CAE ".Lca_check_a_2122521X").
Proof.
  pin_code (pin_op_70 b).
  - exact (transferred b 70 2 (JumpIf CAE) ".Lca_check_a_2122521X" 81
      (pin_local b 70 2 (JumpIf CAE) ".Lca_check_a_2122521X" 81 153 eq_refl eq_refl)).
  - apply stable_branch.
Qed.

Lemma pin_code_72 b : PinCode b 72 5 (Mov64 (Reg RAX) (RM (Mem (slot RSP 40)))).
Proof.
  pin_code (pin_op_72 b).
  - reflexivity.
  - pin_read.
Qed.

Lemma pin_code_77 b : PinCode b 77 7 (Cmp (Reg RAX) (RM (Mem (slot R15 1488)))).
Proof.
  pin_code (pin_op_77 b).
  - reflexivity.
  - pin_read.
Qed.

Lemma pin_code_84 b : PinCode b 84 6 (JumpIf CAE "ca_error").
Proof.
  pin_code (pin_op_84 b).
  - exact (transferred b 84 6 (JumpIf CAE) "ca_error" (-80992)
      (pin_transfer b 84 6 (JumpIf CAE) "ca_error" (-80992) eq_refl)).
  - apply stable_branch.
Qed.

Lemma pin_code_90 b : PinCode b 90 4 (Mov64 (Reg RCX) (RM (Mem (slot R15 24)))).
Proof.
  pin_code (pin_op_90 b).
  - reflexivity.
  - pin_read.
Qed.

Lemma pin_code_94 b : PinCode b 94 5 (MovZX8 RAX (Addr RCX (Some (RAX,Sc1)) 0)).
Proof.
  pin_code (pin_op_94 b).
  - reflexivity.
  - apply fixed_byte.
Qed.

Lemma pin_code_99 b : PinCode b 99 5 (Mov64 (Reg RCX) (RM (Mem (slot RSP 40)))).
Proof.
  pin_code (pin_op_99 b).
  - reflexivity.
  - pin_read.
Qed.

Lemma pin_code_104 b : PinCode b 104 7 (Cmp (Reg RCX) (Imm 21375)).
Proof.
  pin_code (pin_op_104 b).
  - reflexivity.
  - exact I.
Qed.

Lemma pin_code_111 b : PinCode b 111 6 (JumpIf CAE "ca_error").
Proof.
  pin_code (pin_op_111 b).
  - exact (transferred b 111 6 (JumpIf CAE) "ca_error" (-81019)
      (pin_transfer b 111 6 (JumpIf CAE) "ca_error" (-81019) eq_refl)).
  - apply stable_branch.
Qed.

Lemma pin_code_117 b : PinCode b 117 9 (MovZX8 RCX (Addr R15 (Some (RCX,Sc1)) 21507)).
Proof.
  pin_code (pin_op_117 b).
  - reflexivity.
  - apply fixed_byte.
Qed.

Lemma pin_code_126 b : PinCode b 126 3 (Cmp (Reg RAX) (RM (Reg RCX))).
Proof.
  pin_code (pin_op_126 b).
  - reflexivity.
  - exact I.
Qed.

Lemma pin_code_129 b : PinCode b 129 6 (JumpIf CNE "ca_error").
Proof.
  pin_code (pin_op_129 b).
  - exact (transferred b 129 6 (JumpIf CNE) "ca_error" (-81037)
      (pin_transfer b 129 6 (JumpIf CNE) "ca_error" (-81037) eq_refl)).
  - apply stable_branch.
Qed.

Lemma pin_code_135 b : PinCode b 135 6 (Bin Add (Mem (slot RSP 40)) (Imm 1)).
Proof.
  pin_code (pin_op_135 b).
  - reflexivity.
  - unfold EffectAt. cbn [interp readOp readRM]. apply stable_read.
    intro v. cbn [writeRM]. apply fixed_store.
Qed.

Lemma pin_code_141 b : PinCode b 141 4 (Bin Sub (Reg R14) (Imm 1)).
Proof.
  pin_code (pin_op_141 b).
  - reflexivity.
  - exact I.
Qed.

Lemma pin_code_145 b : PinCode b 145 6 (JumpIf CB "ca_exhausted").
Proof.
  pin_code (pin_op_145 b).
  - exact (transferred b 145 6 (JumpIf CB) "ca_exhausted" (-81062)
      (pin_transfer b 145 6 (JumpIf CB) "ca_exhausted" (-81062) eq_refl)).
  - apply stable_branch.
Qed.

Lemma pin_code_151 b : PinCode b 151 2 (Jump ".Lca_check_a_2122521H").
Proof.
  pin_code (pin_op_151 b).
  - exact (transferred b 151 2 Jump ".Lca_check_a_2122521H" (-92)
      (pin_local b 151 2 Jump ".Lca_check_a_2122521H" (-92) 61 eq_refl eq_refl)).
  - exact I.
Qed.

Lemma pin_code_153 b : PinCode b 153 9 (Mov64 (Mem (slot RSP 16)) (Imm 0)).
Proof.
  pin_code (pin_op_153 b).
  - reflexivity.
  - pin_write.
Qed.

Lemma pin_code_162 b : PinCode b 162 4 (Bin Sub (Reg R14) (Imm 1)).
Proof.
  pin_code (pin_op_162 b).
  - reflexivity.
  - exact I.
Qed.

Lemma pin_code_166 b : PinCode b 166 6 (JumpIf CB "ca_exhausted").
Proof.
  pin_code (pin_op_166 b).
  - exact (transferred b 166 6 (JumpIf CB) "ca_exhausted" (-81083)
      (pin_transfer b 166 6 (JumpIf CB) "ca_exhausted" (-81083) eq_refl)).
  - apply stable_branch.
Qed.

Lemma pin_code_172 b : PinCode b 172 5 (Call "ca_f_presize_tables").
Proof.
  pin_code (pin_op_172 b).
  - exact (transferred b 172 5 Call "ca_f_presize_tables" 537767
      (pin_transfer b 172 5 Call "ca_f_presize_tables" 537767 eq_refl)).
  - pin_write.
Qed.

End X64PinNumericBytes.
