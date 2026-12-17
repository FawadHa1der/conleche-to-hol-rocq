(** Match the two disjoint blocks of ca_f_check on the actual mode-3
    path. Each branch uses the displacement in the decoded bytes.
    Guard outcomes follow from the represented stack, table and fuel. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes X64CheckModeInput
  X64CheckModeRun X64DecodeChecker X64SizedImage X64ExecutionBound X64GuardNumericBytes
  X64StoreNumericBytes X64StoreNumericSplit X64MatchedSegment
  AguaLCompilerLeaf AguaLCompilerFuel.
Import ListNotations X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes X64CheckModeInput
  X64CheckModeRun X64DecodeChecker X64SizedImage X64ExecutionBound X64GuardNumericBytes
  X64StoreNumericBytes X64StoreNumericSplit X64MatchedSegment
  AguaLCompilerLeaf AguaLCompilerFuel.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64ModeNumeric.

Definition modeTick b s := execute (checkModeExecutable b (dmem (machine s))) s.
Definition ModePath b := Lockstep (modeTick b) b.
Definition mode_post_bits b := drive_post (modeTick b) (checkModeRun b)
  (fun _ _ H => H) (fun _ _ _ H => H).

Lemma mode_pair_step b n Q d i width op :
  CheckModeFits b -> CheckModeImage b (dmem d) -> (i <= 139)%nat ->
  List.length (modePiece i width) = width -> (width <= 15)%nat ->
  checkModeFetch b (dmem d) (checkModePC b i) = Some (op,checkModePC b (i+width)) ->
  decodeAt (checkModeLabels b) (targetName op) (checkModePC b i) (modePiece i width) =
    Some (op,width) ->
  Fixed (EffectAt (checkModeLabels b) (checkModePC b i) (checkModePC b (i+width)) op d) ->
  All (ModePath b n Q) (interp (checkModeLabels b) (checkModePC b (i+width)) op d
    (fun t => Done (State t (checkModePC b (i+width)))) (fun a t => Done (State t a))) ->
  ModePath b (Datatypes.S n) Q (State d (checkModePC b i)).
Proof.
  intros Fits Image Within Size Width Fetch Full Stable Next.
  eapply locked_step with (next := checkModePC b (i+width)) (op := op)
    (symbols := checkModeLabels b) (width := width) (xs := modePiece i width);
    [|exact (mode_piece_loaded b _ i width Image)|exact Size|exact Width| |
     exact Full| |exact Stable|exact Next].
  - unfold InText. rewrite (checkModePC_unsigned b i Fits Within). lia.
  - unfold checkModePC. apply offset_add.
  - unfold modeTick, execute, checkModeExecutable. cbn [fetch machine pc].
    rewrite Fetch. reflexivity.
Qed.

Lemma mode_decode_11 b :
  decodeAt (checkModeLabels b) (targetName (JumpIf CB "ca_exhausted"))
    (checkModePC b 11) (modePiece 11 6) = Some (JumpIf CB "ca_exhausted",6%nat).
Proof.
  change ((if eqb (add (offset (checkModePC b 11) 6) (W (-80747))) (exhaustedPC b)
    then Some (JumpIf CB "ca_exhausted",6%nat) else None) =
    Some (JumpIf CB "ca_exhausted",6%nat)).
  rewrite relative_address, mode_relative.
  change ((if eqb (exhaustedPC b) (exhaustedPC b)
    then Some (JumpIf CB "ca_exhausted",6%nat) else None) =
    Some (JumpIf CB "ca_exhausted",6%nat)).
  now rewrite eqb_refl.
Qed.

Lemma mode_decode_29 b :
  decodeAt (checkModeLabels b) (targetName (JumpIf CNE ".Lca_check_1E"))
    (checkModePC b 29) (modePiece 29 2) = Some (JumpIf CNE ".Lca_check_1E",2%nat).
Proof.
  change ((if eqb (add (offset (checkModePC b 29) 2) (W 25)) (checkModePC b 56)
    then Some (JumpIf CNE ".Lca_check_1E",2%nat) else None) =
    Some (JumpIf CNE ".Lca_check_1E",2%nat)).
  rewrite relative_address, (mode_local b 29 (Z.of_nat 2) 25 56 eq_refl).
  change ((if eqb (checkModePC b 56) (checkModePC b 56)
    then Some (JumpIf CNE ".Lca_check_1E",2%nat) else None) =
    Some (JumpIf CNE ".Lca_check_1E",2%nat)).
  now rewrite eqb_refl.
Qed.

Lemma mode_decode_64 b :
  decodeAt (checkModeLabels b) (targetName (JumpIf CNE ".Lca_check_21E"))
    (checkModePC b 64) (modePiece 64 2) = Some (JumpIf CNE ".Lca_check_21E",2%nat).
Proof.
  change ((if eqb (add (offset (checkModePC b 64) 2) (W 25)) (checkModePC b 91)
    then Some (JumpIf CNE ".Lca_check_21E",2%nat) else None) =
    Some (JumpIf CNE ".Lca_check_21E",2%nat)).
  rewrite relative_address, (mode_local b 64 (Z.of_nat 2) 25 91 eq_refl).
  change ((if eqb (checkModePC b 91) (checkModePC b 91)
    then Some (JumpIf CNE ".Lca_check_21E",2%nat) else None) =
    Some (JumpIf CNE ".Lca_check_21E",2%nat)).
  now rewrite eqb_refl.
Qed.

Lemma mode_decode_77 b :
  decodeAt (checkModeLabels b) (targetName (JumpIf CB "ca_exhausted"))
    (checkModePC b 77) (modePiece 77 6) = Some (JumpIf CB "ca_exhausted",6%nat).
Proof.
  change ((if eqb (add (offset (checkModePC b 77) 6) (W (-80813))) (exhaustedPC b)
    then Some (JumpIf CB "ca_exhausted",6%nat) else None) =
    Some (JumpIf CB "ca_exhausted",6%nat)).
  rewrite relative_address, mode_relative.
  change ((if eqb (exhaustedPC b) (exhaustedPC b)
    then Some (JumpIf CB "ca_exhausted",6%nat) else None) =
    Some (JumpIf CB "ca_exhausted",6%nat)).
  now rewrite eqb_refl.
Qed.

Lemma mode_decode_87 b :
  decodeAt (checkModeLabels b) (targetName (Jump "ca_f_check_a"))
    (checkModePC b 87) (modePiece 87 2) = Some (Jump "ca_f_check_a",2%nat).
Proof.
  change ((if eqb (add (offset (checkModePC b 87) 2) (W 50)) (checkAPC b)
    then Some (Jump "ca_f_check_a",2%nat) else None) =
    Some (Jump "ca_f_check_a",2%nat)).
  rewrite relative_address, mode_relative.
  change ((if eqb (checkAPC b) (checkAPC b)
    then Some (Jump "ca_f_check_a",2%nat) else None) =
    Some (Jump "ca_f_check_a",2%nat)).
  now rewrite eqb_refl.
Qed.

Lemma matched_stack_guard b n Q d limit :
  CheckModeFits b -> CheckModeImage b (dmem d) ->
  load 8 (dmem d) (addr d (slot R15 8)) = Some (U limit) ->
  U limit + 16 <= U (regs d RSP) ->
  ModePath b n Q (State (tested d limit) (checkModePC b 17)) ->
  ModePath b (4+n) Q (State d (checkPC b)).
Proof.
  intros Fits Image Read Room Next. rewrite <- check_mode_start.
  eapply mode_pair_step with (i := 0%nat) (width := 3%nat) (op := Mov64 (Reg RAX) (RM (Reg RSP)));
    [exact Fits|exact Image|lia|reflexivity|lia|exact (fetch_0 b _ Image)|
     reflexivity|exact I|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply mode_pair_step with (i := 3%nat) (width := 4%nat) (op := Bin Sub (Reg RAX) (RM (Mem (slot R15 8))));
    [exact Fits|exact Image|lia|reflexivity|lia|exact (fetch_3 b _ Image)|
     reflexivity|unfold EffectAt; cbn [interp readOp readRM]; apply stable_read; intro v; exact I|].
  cbn [interp readOp]. unfold readRM at 1. apply readMem_wp. exists (U limit).
  split; [exact Read|]. rewrite W_U, readReg64, writeReg64. cbn [All].
  eapply mode_pair_step with (i := 7%nat) (width := 4%nat) (op := Cmp (Reg RAX) (Imm 16));
    [exact Fits|exact Image|lia|reflexivity|lia|exact (fetch_7 b _ Image)|
     reflexivity|exact I|]. cbn [interp]. rewrite readReg64. cbn [readOp].
  change (ModePath b (Datatypes.S n) Q (State (tested d limit) (checkModePC b 11))).
  eapply mode_pair_step with (i := 11%nat) (width := 6%nat) (op := JumpIf CB "ca_exhausted");
    [exact Fits|exact Image|lia|reflexivity|lia|exact (fetch_11 b _ Image)|
     exact (mode_decode_11 b)|apply stable_branch|]. cbn [interp].
  rewrite (stack_enough d limit Room). exact Next.
Qed.

Lemma matched_first_mode b n Q d :
  CheckModeFits b -> CheckModeImage b (dmem d) ->
  load 8 (dmem d) (addr d (slot R15 42976)) = Some 3 ->
  ModePath b n Q (State (compared (reserved d) 1) (checkModePC b 56)) ->
  ModePath b (3+n) Q (State d (checkModePC b 17)).
Proof.
  intros Fits Image Read Next.
  eapply mode_pair_step with (i := 17%nat) (width := 4%nat) (op := Bin Sub (Reg RSP) (Imm 8));
    [exact Fits|exact Image|lia|reflexivity|lia|exact (fetch_17 b _ Image)|
     reflexivity|exact I|].
  cbn [interp readOp]. rewrite readReg64, writeReg64.
  change (ModePath b (2+n) Q (State (reserved d) (checkModePC b 21))).
  eapply mode_pair_step with (i := 21%nat) (width := 8%nat) (op := Cmp (Mem (slot R15 42976)) (Imm 1));
    [exact Fits|exact Image|lia|reflexivity|lia|exact (fetch_21 b _ Image)|
     reflexivity|unfold EffectAt; cbn [interp readOp readRM]; apply stable_read; intro v; exact I|]. cbn [interp readRM].
  apply readMem_wp. exists 3. split; [exact Read|].
  change (ModePath b (Datatypes.S n) Q (State (compared (reserved d) 1) (checkModePC b 29))).
  eapply mode_pair_step with (i := 29%nat) (width := 2%nat) (op := JumpIf CNE ".Lca_check_1E");
    [exact Fits|exact Image|lia|reflexivity|lia|exact (fetch_29 b _ Image)|
     exact (mode_decode_29 b)|apply stable_branch|]. exact Next.
Qed.

Lemma matched_third_mode b n Q d :
  CheckModeFits b -> CheckModeImage b (dmem d) ->
  load 8 (dmem d) (addr d (slot R15 42976)) = Some 3 ->
  ModePath b n Q (State (compared d 3) (checkModePC b 66)) ->
  ModePath b (2+n) Q (State d (checkModePC b 56)).
Proof.
  intros Fits Image Read Next.
  eapply mode_pair_step with (i := 56%nat) (width := 8%nat) (op := Cmp (Mem (slot R15 42976)) (Imm 3));
    [exact Fits|exact Image|lia|reflexivity|lia|exact (fetch_56 b _ Image)|
     reflexivity|unfold EffectAt; cbn [interp readOp readRM]; apply stable_read; intro v; exact I|]. cbn [interp readRM].
  apply readMem_wp. exists 3. split; [exact Read|].
  change (ModePath b (Datatypes.S n) Q (State (compared d 3) (checkModePC b 64))).
  eapply mode_pair_step with (i := 64%nat) (width := 2%nat) (op := JumpIf CNE ".Lca_check_21E");
    [exact Fits|exact Image|lia|reflexivity|lia|exact (fetch_64 b _ Image)|
     exact (mode_decode_64 b)|apply stable_branch|]. exact Next.
Qed.

Lemma matched_check_a_jump b d (Q : state -> Prop) : CheckModeFits b -> CheckModeImage b (dmem d) -> 0 < U (regs d R14) ->
  Q (State (restored (burned (setReg d RDI (W 0)))) (checkAPC b)) ->
  ModePath b 5 Q (State d (checkModePC b 66)).
Proof.
  intros Fits Image Fuel Next.
  eapply mode_pair_step with (i := 66%nat) (width := 7%nat) (op := Mov64 (Reg RDI) (Imm 0));
    [exact Fits|exact Image|lia|reflexivity|lia|exact (fetch_66 b _ Image)|
     reflexivity|exact I|]. cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply mode_pair_step with (i := 73%nat) (width := 4%nat) (op := Bin Sub (Reg R14) (Imm 1));
    [exact Fits|exact Image|lia|reflexivity|lia|exact (fetch_73 b _ Image)|
     reflexivity|exact I|]. cbn [interp readOp]. rewrite readReg64, writeReg64.
  change (ModePath b 3 Q (State (burned (setReg d RDI (W 0))) (checkModePC b 77))).
  eapply mode_pair_step with (i := 77%nat) (width := 6%nat) (op := JumpIf CB "ca_exhausted");
    [exact Fits|exact Image|lia|reflexivity|lia|exact (fetch_77 b _ Image)|
     exact (mode_decode_77 b)|apply stable_branch|]. cbn [interp]. rewrite empty_carry.
  assert (NZ : (U (regs (setReg d RDI (W 0)) R14) =? 0) = false).
  { change ((U (regs d R14) =? 0) = false). apply Z.eqb_neq. lia. }
  rewrite NZ. cbn [All].
  eapply mode_pair_step with (i := 83%nat) (width := 4%nat) (op := Bin Add (Reg RSP) (Imm 8));
    [exact Fits|exact Image|lia|reflexivity|lia|exact (fetch_83 b _ Image)|
     reflexivity|exact I|]. cbn [interp readOp]. rewrite readReg64, writeReg64.
  eapply mode_pair_step with (i := 87%nat) (width := 2%nat) (op := Jump "ca_f_check_a");
    [exact Fits|exact Image|lia|reflexivity|lia|exact (fetch_87 b _ Image)|
     exact (mode_decode_87 b)|exact I|]. exact Next.
Qed.

Theorem matched_mode_three b d limit (Q : state -> Prop) :
  CheckModeFits b -> CheckModeImage b (dmem d) -> Mode3Input d limit ->
  Q (State (checkAState d limit) (checkAPC b)) ->
  ModePath b 14 Q (State d (checkPC b)).
Proof.
  intros Fits Image [Read Room Mode Fuel] Next.
  eapply matched_stack_guard with (n:=10%nat); [exact Fits|exact Image|exact Read|exact Room|].
  eapply matched_first_mode with (n:=7%nat); [exact Fits|exact Image|exact Mode|].
  eapply matched_third_mode with (n:=5%nat); [exact Fits|exact Image|exact Mode|].
  exact (matched_check_a_jump b (selected d limit) Q Fits Image Fuel Next).
Qed.

End X64ModeNumeric.
