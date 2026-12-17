(** Strengthen the existing current-memory series with full-decoder
    equations on its loaded instruction prefixes. Relocated addresses
    stay in text. Unlike the preceding CALL, high-tier AND consumes an
    actual flag bit, so [BodyTrace] retains both continuations. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckACapBytes X64CheckModeBytes
  X64CapBodyGroups X64CapBodyBytes X64DecodeRM X64DecodeAlu X64DecodeChecker X64SizedImage
  X64ExecutionBound X64NumericExecution X64AlignedPrefix X64GuardNumericBytes
  X64StoreNumericBytes X64StoreNumericSplit X64MatchedSegment AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckACapBytes X64CheckModeBytes
  X64CapBodyGroups X64CapBodyBytes X64DecodeRM X64DecodeAlu X64DecodeChecker X64SizedImage
  X64ExecutionBound X64NumericExecution X64AlignedPrefix X64GuardNumericBytes
  X64StoreNumericBytes X64StoreNumericSplit X64MatchedSegment AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CapNumericSeries.

Definition bodyTick b s := execute (bodyExecutable b (dmem (machine s))) s.
Definition BodyTrace b := Aligned (bodyTick b) (InText b).
Definition body_post_bits b := drive_post (bodyTick b) (bodyRun b)
  (fun _ _ H => H) (fun _ _ _ H => H).

Definition Located b m p xs :=
  BytesAt m p xs /\ forall i, (i < List.length xs)%nat -> InText b (offset p i).
Definition JointEncoding b p xs op width :=
  BodyEncoding b p xs op width /\ (0 < width)%nat /\
  decodeAt (bodyLabels b) (targetName op) p xs = Some (op,width).
Definition JointFetch b m p op width :=
  InText b p /\ bodyFetch b m p = Some (op,offset p width) /\
  forall d, dmem d = m ->
    numericExecute (State d p) = EffectAt (bodyLabels b) p (offset p width) op d.

Inductive JointSeries (b:Z) : word -> list (instruction * nat) -> memory -> Prop :=
| joint_nil : forall p m, JointSeries b p [] m
| joint_cons : forall p op width rest m,
    JointFetch b m p op width ->
    JointSeries b (offset p width) rest m ->
    JointSeries b p ((op,width)::rest) m.

Lemma joint_head b p op width rest m : JointSeries b p ((op,width)::rest) m ->
  JointFetch b m p op width.
Proof. intro Code. inversion Code. assumption. Qed.
Lemma joint_tail b p op width rest m : JointSeries b p ((op,width)::rest) m ->
  JointSeries b (offset p width) rest m.
Proof. intro Code. inversion Code. assumption. Qed.

Lemma located_split b m p xs ys : Located b m p (xs ++ ys) ->
  Located b m p xs /\ Located b m (offset p (List.length xs)) ys.
Proof.
  intros [Loaded Inside].
  destruct (bytes_split m p xs ys Loaded) as [Head Rest].
  split.
  - split; [exact Head|]. intros i I. apply Inside. rewrite List.length_app. lia.
  - split; [exact Rest|]. intros i I. rewrite offset_add. apply Inside.
    rewrite List.length_app. lia.
Qed.

Local Opaque numericExecute.
Lemma joint_loaded b m p xs op width :
  JointEncoding b p xs op width -> Located b m p xs -> JointFetch b m p op width.
Proof.
  intros [Encoding [Positive Full]] [Loaded Inside].
  pose proof (fetch_loaded b m p xs op width Encoding Loaded) as Fetch.
  destruct Encoding as [Size [Width Decode]].
  split.
  - specialize (Inside O ltac:(lia)). now rewrite offset_zero in Inside.
  - split; [exact Fetch|]. intros d Memory. subst m width.
    exact (numeric_single (bodyLabels b) p xs op d Loaded ltac:(lia) Full).
Qed.

Lemma joint_slice b p m xs op width ops :
  JointEncoding b p (firstn width xs) op width -> Located b m p xs ->
  (Located b m (offset p width) (skipn width xs) ->
    JointSeries b (offset p width) ops m) ->
  JointSeries b p ((op,width)::ops) m.
Proof.
  intros Encoding Loaded Next.
  rewrite <- (firstn_skipn width xs) in Loaded.
  destruct (located_split _ _ _ _ _ Loaded) as [Head Rest].
  constructor.
  - exact (joint_loaded b m p _ op width Encoding Head).
  - rewrite (proj1 (proj1 Encoding)) in Rest. exact (Next Rest).
Qed.

Lemma joint_step b n Q d p op width :
  JointFetch b (dmem d) p op width ->
  All (BodyTrace b n Q)
    (interp (bodyLabels b) (offset p width) op d
      (fun t => Done (State t (offset p width))) (fun a t => Done (State t a))) ->
  BodyTrace b (Datatypes.S n) Q (State d p).
Proof.
  intros [Here [Fetch Numeric]] Next.
  assert (Small : bodyTick b (State d p) =
      EffectAt (bodyLabels b) p (offset p width) op d).
  { unfold bodyTick, execute, bodyExecutable. cbn [fetch machine pc]. rewrite Fetch. reflexivity. }
  split; [exact Here|]. rewrite Small. split; [exact (Numeric d eq_refl)|exact Next].
Qed.

(** Resolve variable payloads at the list level before any arithmetic
    reduction. The encoded limits, including the two final pools, all
    fit the positive signed 64-bit range. *)
Local Lemma payload xs :
  unsignedLE (List.length xs) xs = Some (X64DeclineBytes.littleEndian (map UB xs)).
Proof.
  induction xs as [|a xs IH]; [reflexivity|].
  cbn [List.length unsignedLE X64DeclineBytes.littleEndian map]. rewrite IH. reflexivity.
Qed.

Local Lemma signed_payload32 xs : List.length xs = 4%nat ->
  signedLE 4 xs = Some (signExtend32 (X64DeclineBytes.littleEndian (map UB xs))).
Proof.
  intro N. pose proof (payload xs) as Read. rewrite N in Read.
  assert (Size : 2 ^ (8 * Z.of_nat 4) = 4294967296) by (vm_compute; reflexivity).
  assert (Half : 4294967296 / 2 = 2147483648) by (vm_compute; reflexivity).
  unfold signedLE. rewrite Size.
  cbv beta iota zeta delta [Nat.eqb orb].
  rewrite Half, Read. reflexivity.
Qed.

Local Lemma signed_payload64 xs : List.length xs = 8%nat ->
  signedLE 8 xs = Some (signed64 (X64DeclineBytes.littleEndian (map UB xs))).
Proof.
  intro N. pose proof (payload xs) as Read. rewrite N in Read.
  assert (Size : 2 ^ (8 * Z.of_nat 8) = wordModulus) by (vm_compute; reflexivity).
  assert (Half : wordModulus / 2 = halfModulus) by (vm_compute; reflexivity).
  unfold signedLE. rewrite Size.
  cbv beta iota zeta delta [Nat.eqb orb].
  rewrite Half, Read. reflexivity.
Qed.

Local Lemma read_displacement z : signed32 z -> signedLE 4 (le32 z) = Some z.
Proof.
  intro Fit. rewrite (signed_payload32 (le32 z) eq_refl).
  now rewrite le32_signed by exact Fit.
Qed.

Local Lemma limit_read z : 0 <= z < halfModulus -> signedLE 8 (le64 z) = Some z.
Proof.
  intro Fit. rewrite (signed_payload64 (le64 z) eq_refl).
  rewrite le64_unsigned by (unfold halfModulus in Fit; unfold wordModulus; lia).
  unfold signed64. rewrite (proj2 (Z.ltb_lt z halfModulus)) by lia. reflexivity.
Qed.

Local Opaque le32 le64 signedLE.

Local Lemma load_header b p xs z :
  signedLE 8 xs = Some z ->
  decodeAt (bodyLabels b) (targetName (Mov64 (Reg RAX) (Imm z))) p
    (B 72 :: B 184 :: xs) = Some (Mov64 (Reg RAX) (Imm z),10%nat).
Proof.
  intro Read.
  change (widen 2 (match signedLE 8 xs with
    | Some v => Some (Mov64 (Reg RAX) (Imm v),8%nat) | None => None end) =
    Some (Mov64 (Reg RAX) (Imm z),10%nat)).
  rewrite Read. reflexivity.
Qed.

Lemma joint_limit b p z : 0 <= z < halfModulus ->
  JointEncoding b p (limitBytes z) (Mov64 (Reg RAX) (Imm z)) 10.
Proof.
  intro Fit. split.
  - apply limit_encoding. unfold halfModulus in Fit. unfold wordModulus. lia.
  - split; [lia|]. exact (load_header b p (le64 z) z (limit_read z Fit)).
Qed.

Local Lemma load_tier_header xs z : signedLE 4 xs = Some z ->
  decodeRM 73 (B 140 :: B 207 :: xs) = Some (RCX,Mem (Addr R15 (Some (RCX,Sc8)) z),6%nat).
Proof.
  intro Read.
  change (option_map (fun v => (RCX,Mem (Addr R15 (Some (RCX,Sc8)) v),6%nat)) (signedLE 4 xs) =
    Some (RCX,Mem (Addr R15 (Some (RCX,Sc8)) z),6%nat)).
  rewrite Read. reflexivity.
Qed.

Lemma joint_load_tier b p z : signed32 z ->
  JointEncoding b p (loadTierBytes z) (Mov64 (Reg RCX) (RM (Mem (Addr R15 (Some (RCX,Sc8)) z)))) 8.
Proof.
  intro Fit. split; [apply load_tier_encoding; exact Fit|split; [lia|]].
  change (widen 2 (decodeMove 73 139 (B 140 :: B 207 :: le32 z)) =
    Some (Mov64 (Reg RCX) (RM (Mem (Addr R15 (Some (RCX,Sc8)) z))),8%nat)).
  unfold decodeMove. rewrite (load_tier_header _ z (read_displacement z Fit)). reflexivity.
Qed.

Local Lemma load_low_header xs z : signedLE 4 xs = Some z ->
  decodeRM 73 (B 143 :: xs) = Some (RCX,Mem (slot R15 z),5%nat).
Proof.
  intro Read.
  change (option_map (fun v => (RCX,Mem (slot R15 v),5%nat)) (signedLE 4 xs) =
    Some (RCX,Mem (slot R15 z),5%nat)).
  rewrite Read. reflexivity.
Qed.

Lemma joint_load_low b p z : signed32 z ->
  JointEncoding b p (loadLowBytes z) (Mov64 (Reg RCX) (RM (Mem (slot R15 z)))) 7.
Proof.
  intro Fit. split; [apply load_low_encoding; exact Fit|split; [lia|]].
  change (widen 2 (decodeMove 73 139 (B 143 :: le32 z)) =
    Some (Mov64 (Reg RCX) (RM (Mem (slot R15 z))),7%nat)).
  unfold decodeMove. rewrite (load_low_header _ z (read_displacement z Fit)). reflexivity.
Qed.

Local Lemma compare_low_header xs z : signedLE 4 xs = Some z ->
  decodeRM 73 (B 135 :: xs) = Some (RAX,Mem (slot R15 z),5%nat).
Proof.
  intro Read.
  change (option_map (fun v => (RAX,Mem (slot R15 v),5%nat)) (signedLE 4 xs) =
    Some (RAX,Mem (slot R15 z),5%nat)).
  rewrite Read. reflexivity.
Qed.

Lemma joint_compare_low b p z : signed32 z ->
  JointEncoding b p (cmpLowBytes z) (Cmp (Reg RAX) (RM (Mem (slot R15 z)))) 7.
Proof.
  intro Fit. split; [apply compare_low_encoding; exact Fit|split; [lia|]].
  change (widen 2 (aluRegisters 73 (B 135 :: le32 z) true Cmp) =
    Some (Cmp (Reg RAX) (RM (Mem (slot R15 z))),7%nat)).
  unfold aluRegisters. rewrite (compare_low_header _ z (read_displacement z Fit)). reflexivity.
Qed.

Local Lemma memory_header z tail : signed32 z ->
  decodeRM 73 (B 191 :: (le32 z ++ tail)) = Some (RDI,Mem (slot R15 z),5%nat).
Proof.
  intro Fit.
  change (option_map (fun v => (RDI,Mem (slot R15 v),5%nat)) (signedLE 4 (le32 z ++ tail)) =
    Some (RDI,Mem (slot R15 z),5%nat)).
  rewrite (proj2 (signedLE_prefix 4 (le32 z) tail z (read_displacement z Fit))). reflexivity.
Qed.

Local Transparent le32 signedLE.

Lemma joint_minimum b p z : signed32 z ->
  JointEncoding b p (bodyMinimumBytes z) (Cmp (Mem (slot R15 z)) (Imm 256)) 11.
Proof.
  intro Fit. split; [apply minimum_encoding; exact Fit|split; [lia|]].
  change (widen 2 (aluGroup 73 4 (B 191 :: (le32 z ++ [B 0;B 1;B 0;B 0]))) =
    Some (Cmp (Mem (slot R15 z)) (Imm 256),11%nat)).
  unfold aluGroup. rewrite (memory_header z _ Fit). reflexivity.
Qed.

Lemma joint_nonzero b p z : signed32 z ->
  JointEncoding b p (bodyNonzeroBytes z) (Cmp (Mem (slot R15 z)) (Imm 0)) 8.
Proof.
  intro Fit. split; [apply nonzero_encoding; exact Fit|split; [lia|]].
  change (widen 2 (aluGroup 73 1 (B 191 :: (le32 z ++ [B 0]))) =
    Some (Cmp (Mem (slot R15 z)) (Imm 0),8%nat)).
  unfold aluGroup. rewrite (memory_header z _ Fit). reflexivity.
Qed.

Lemma joint_branch b p z : signed32 z -> W (U p + 6 + z) = abortPC b ->
  JointEncoding b p (branchBytes z) (JumpIf CBE "ca_abort") 6.
Proof.
  intros Fit Target. split; [apply branch_encoding; assumption|split; [lia|]].
  change (relative (bodyLabels b) "ca_abort" p (JumpIf CBE) 6 4 (le32 z) =
    Some (JumpIf CBE "ca_abort",6%nat)).
  unfold relative. rewrite (read_displacement z Fit), relative_address.
  change ((if eqb (W (U p + 6 + z)) (abortPC b)
    then Some (JumpIf CBE "ca_abort",6%nat) else None) =
    Some (JumpIf CBE "ca_abort",6%nat)).
  now rewrite Target, eqb_refl.
Qed.

Lemma joint_below b p z : signed32 z -> W (U p + 6 + z) = abortPC b ->
  JointEncoding b p (bodyBelowBytes z) (JumpIf CB "ca_abort") 6.
Proof.
  intros Fit Target. split; [apply below_encoding; assumption|split; [lia|]].
  change (relative (bodyLabels b) "ca_abort" p (JumpIf CB) 6 4 (le32 z) =
    Some (JumpIf CB "ca_abort",6%nat)).
  unfold relative. rewrite (read_displacement z Fit), relative_address.
  change ((if eqb (W (U p + 6 + z)) (abortPC b)
    then Some (JumpIf CB "ca_abort",6%nat) else None) =
    Some (JumpIf CB "ca_abort",6%nat)).
  now rewrite Target, eqb_refl.
Qed.

Lemma joint_equal b p z : signed32 z -> W (U p + 6 + z) = abortPC b ->
  JointEncoding b p (bodyEqualBytes z) (JumpIf CE "ca_abort") 6.
Proof.
  intros Fit Target. split; [apply equal_encoding; assumption|split; [lia|]].
  change (relative (bodyLabels b) "ca_abort" p (JumpIf CE) 6 4 (le32 z) =
    Some (JumpIf CE "ca_abort",6%nat)).
  unfold relative. rewrite (read_displacement z Fit), relative_address.
  change ((if eqb (W (U p + 6 + z)) (abortPC b)
    then Some (JumpIf CE "ca_abort",6%nat) else None) =
    Some (JumpIf CE "ca_abort",6%nat)).
  now rewrite Target, eqb_refl.
Qed.

Lemma joint_reason b p :
  JointEncoding b p abortArgBytes (Mov64 (Reg RBX) (Imm 576)) 7.
Proof. split; [apply reason_encoding|split; [lia|reflexivity]]. Qed.
Lemma joint_tier_move b p :
  JointEncoding b p (firstn 7 tierBytes) (Mov64 (Reg RCX) (Imm 1)) 7.
Proof. split; [apply tier_move_encoding|split; [lia|reflexivity]]. Qed.
Lemma joint_tier_mask b p :
  JointEncoding b p (skipn 7 tierBytes) (Bin And (Reg RCX) (Imm 1)) 4.
Proof. split; [apply tier_mask_encoding|split; [lia|reflexivity]]. Qed.
Lemma joint_subtract18 b p :
  JointEncoding b p sub18Bytes (Bin Sub (Reg RCX) (Imm 18)) 4.
Proof. split; [apply subtract18_encoding|split; [lia|reflexivity]]. Qed.
Lemma joint_compare_rcx b p :
  JointEncoding b p cmpRCXBytes (Cmp (Reg RAX) (RM (Reg RCX))) 3.
Proof. split; [apply compare_rcx_encoding|split; [lia|reflexivity]]. Qed.
Lemma joint_entry b p : JointEncoding b p bodyEntryBytes (Bin Sub (Reg RSP) (Imm 8)) 4.
Proof. split; [apply entry_encoding|split; [lia|reflexivity]]. Qed.
Lemma joint_zero b p : JointEncoding b p bodyZeroBytes (Mov64 (Reg RAX) (Imm 0)) 7.
Proof. split; [apply zero_encoding|split; [lia|reflexivity]]. Qed.
Lemma joint_restore b p : JointEncoding b p bodyRestoreBytes (Bin Add (Reg RSP) (Imm 8)) 4.
Proof. split; [apply restore_encoding|split; [lia|reflexivity]]. Qed.
Lemma joint_return b p : JointEncoding b p bodyRetBytes Ret 1.
Proof. split; [apply return_encoding|split; [lia|reflexivity]]. Qed.

Lemma joint_skip b :
  JointEncoding b (bodyPC b 6601) bodySkipBytes (Jump ".Lca_cap_check_0R") 2.
Proof.
  split; [apply skip_encoding|split; [lia|]].
  change ((if eqb (add (offset (bodyPC b 6601) 2) (W 7)) (bodyPC b 6610)
    then Some (Jump ".Lca_cap_check_0R",2%nat) else None) =
    Some (Jump ".Lca_cap_check_0R",2%nat)).
  rewrite relative_address, body_relative.
  assert (Target : bodyPC b 6610 = W (b + 1832273)).
  { rewrite body_address. change (W (b + 1825663 + 6610) = W (b + 1832273)).
    f_equal. lia. }
  rewrite Target.
  change ((if eqb (W (b + 1832273)) (W (b + 1832273))
    then Some (Jump ".Lca_cap_check_0R",2%nat) else None) =
    Some (Jump ".Lca_cap_check_0R",2%nat)).
  now rewrite eqb_refl.
Qed.
End X64CapNumericSeries.
