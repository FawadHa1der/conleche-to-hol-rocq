(** ca_f_cap_check tests 181 word-array lengths before its five tail
    guards. Each concrete group carries its two signed displacements.
    The effective high-tier length address includes the scaled index.
    The instruction list describes what the separate current-memory
    decoder must produce. No executable or branch outcome is assumed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64DeclineBytes
  AguaL AguaLCompilerLeaf AguaLTable AguaLTableFacts AguaLCapacity.
Import ListNotations X64Words X64 X64Memory X64DeclineBytes
  AguaLCompilerLeaf AguaLTable AguaLTableFacts AguaLCapacity.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CapBodyGroups.

(** Repeated Euclidean division gives the low bytes of a negative rel32
    as well as the unsigned bytes of a MOVABS immediate. *)
Fixpoint littleBytes (n : nat) (z : Z) : list byte :=
  match n with
  | O => []
  | Datatypes.S k => B z :: littleBytes k (z / 256)
  end.
Definition le32 z := littleBytes 4 z.
Definition le64 z := littleBytes 8 z.
Definition signed32 z := -2147483648 <= z < 2147483648.

Lemma little_bytes_value n z :
  X64DeclineBytes.littleEndian (map UB (littleBytes n z)) = z mod bytesModulus n.
Proof.
  revert z. induction n as [|n IH]; intro z.
  - change (0 = z mod 1). now rewrite Z.mod_1_r.
  - change (UB (B z) + 256 * X64DeclineBytes.littleEndian (map UB (littleBytes n (z/256))) =
      z mod (256 * bytesModulus n)).
    rewrite UB_B, IH. symmetry. apply Z.rem_mul_r; [lia|apply bytesModulus_pos].
Qed.
Lemma le32_signed z : signed32 z ->
  signExtend32 (X64DeclineBytes.littleEndian (map UB (le32 z))) = z.
Proof.
  unfold signed32, le32. intro Bound. rewrite little_bytes_value.
  change (signExtend32 (z mod 4294967296) = z). unfold signExtend32.
  destruct (Z_le_dec 0 z) as [Pos|Neg].
  - rewrite Z.mod_small by lia. rewrite (proj2 (Z.ltb_lt z 2147483648)) by lia. reflexivity.
  - replace (z mod 4294967296) with (z + 4294967296).
    + rewrite (proj2 (Z.ltb_ge (z + 4294967296) 2147483648)) by lia. lia.
    + apply Z.mod_unique with (q:= -1); [left; lia|lia].
Qed.
Lemma le64_unsigned z : 0 <= z < wordModulus ->
  X64DeclineBytes.littleEndian (map UB (le64 z)) = z.
Proof.
  intro Bound. unfold le64. rewrite little_bytes_value. apply Z.mod_small. exact Bound.
Qed.

Record CapGroup := Group {
  highTier : bool;
  subtract18 : bool;
  disp32 : Z;
  rel32 : Z
}.

Definition groupLimit g :=
  if subtract18 g then 2305843009213693934 else 4611686018427387904.
Definition groupWidth g : nat :=
  if highTier g then (if subtract18 g then 49 else 45)
  else (if subtract18 g then 37 else 30).
Definition groupSteps g : nat :=
  if highTier g then (if subtract18 g then 8 else 7)
  else (if subtract18 g then 6 else 4).

Definition abortArgBytes := [B 72;B 199;B 195;B 64;B 2;B 0;B 0].
Definition limitBytes z := [B 72;B 184] ++ le64 z.
Definition tierBytes :=
  [B 72;B 199;B 193;B 1;B 0;B 0;B 0] ++ [B 72;B 131;B 225;B 1].
Definition loadTierBytes z := [B 73;B 139;B 140;B 207] ++ le32 z.
Definition loadLowBytes z := [B 73;B 139;B 143] ++ le32 z.
Definition cmpLowBytes z := [B 73;B 59;B 135] ++ le32 z.
Definition sub18Bytes := [B 72;B 131;B 233;B 18].
Definition cmpRCXBytes := [B 72;B 57;B 200].
Definition branchBytes z := [B 15;B 134] ++ le32 z.
Definition operandBytes (high cons : bool) z :=
  if high then tierBytes ++ loadTierBytes z ++ (if cons then sub18Bytes else []) ++ cmpRCXBytes
  else if cons then loadLowBytes z ++ sub18Bytes ++ cmpRCXBytes
  else cmpLowBytes z.
Definition groupBytes g :=
  abortArgBytes ++ limitBytes (groupLimit g) ++
  operandBytes (highTier g) (subtract18 g) (disp32 g) ++ branchBytes (rel32 g).

Definition operandInstructions (high cons : bool) z : list (instruction * nat) :=
  if high then
    [(Mov64 (Reg RCX) (Imm 1),7%nat);
     (Bin And (Reg RCX) (Imm 1),4%nat);
     (Mov64 (Reg RCX) (RM (Mem (Addr R15 (Some (RCX,Sc8)) z))),8%nat)] ++
    (if cons then [(Bin Sub (Reg RCX) (Imm 18),4%nat)] else []) ++
    [(Cmp (Reg RAX) (RM (Reg RCX)),3%nat)]
  else if cons then
    [(Mov64 (Reg RCX) (RM (Mem (slot R15 z))),7%nat);
     (Bin Sub (Reg RCX) (Imm 18),4%nat);
     (Cmp (Reg RAX) (RM (Reg RCX)),3%nat)]
  else [(Cmp (Reg RAX) (RM (Mem (slot R15 z))),7%nat)].
Definition groupInstructions g :=
  [(Mov64 (Reg RBX) (Imm 576),7%nat);
   (Mov64 (Reg RAX) (Imm (groupLimit g)),10%nat)] ++
  operandInstructions (highTier g) (subtract18 g) (disp32 g) ++
  [(JumpIf CBE "ca_abort",6%nat)].

Lemma group_limit_range g : 0 <= groupLimit g < wordModulus.
Proof. unfold groupLimit, wordModulus. destruct (subtract18 g); lia. Qed.
Lemma group_bytes_width g : List.length (groupBytes g) = groupWidth g.
Proof. destruct g as [[] [] disp rel]; reflexivity. Qed.
Lemma group_steps g : List.length (groupInstructions g) = groupSteps g.
Proof. destruct g as [[] [] disp rel]; reflexivity. Qed.
Lemma group_instruction_width g :
  fold_right Nat.add 0%nat (map snd (groupInstructions g)) = groupWidth g.
Proof. destruct g as [[] [] disp rel]; reflexivity. Qed.

Fixpoint groupImage (gs : list CapGroup) : list byte :=
  match gs with [] => [] | g::rest => groupBytes g ++ groupImage rest end.
Fixpoint groupCount (gs : list CapGroup) : nat :=
  match gs with [] => O | g::rest => (groupSteps g + groupCount rest)%nat end.

(** Byte offsets start at the first ca_f_cap_check instruction. Match
    the JBE destination at the end of this group, including its six
    branch bytes. The memory comparison uses the signed disp32 and,
    only for the high tier, the scaled index 1 * 8. *)
Record slotMatches t (off : nat) g s : Prop := {
  sm_high : highTier g = AguaL.hi (capacityArray s);
  sm_cons : subtract18 g = capacityCons s;
  sm_domain : dom64 t (capacityArray s) = true;
  sm_disp : disp32 g + (if highTier g then 8 else 0) =
    dlen t (pos64 t (capacityArray s));
  sm_disp_fit : signed32 (disp32 g);
  sm_rel_fit : signed32 (rel32 g);
  sm_target : 1825663 + Z.of_nat (off + groupWidth g) + rel32 g = 1763554
}.

Lemma slot_bounds t off g s : slotMatches t off g s ->
  (nb t <= pos64 t (capacityArray s) < nb t + nw t)%nat.
Proof. intro Match. apply table_pos64_bounds. exact (sm_domain t off g s Match). Qed.

Lemma slot_low_disp t off g s : slotMatches t off g s ->
  disp32 g = dlen t (pos64 t (AguaL.tier0 (AguaL.arr (capacityArray s)))).
Proof.
  intro Match. pose proof (sm_disp t off g s Match) as Disp.
  pose proof (sm_domain t off g s Match) as Domain.
  rewrite (sm_high t off g s Match) in Disp.
  revert Disp Domain. destruct (capacityArray s) as [a []]; intros Disp Domain.
  - change (disp32 g + 8 = dlen t (pos64 t (tier1 a))) in Disp.
    rewrite (proj2 (@table_adjacent t a Domain)) in Disp.
    change (disp32 g = dlen t (pos64 t (AguaL.tier0 a))).
    unfold dlen in Disp |- *. rewrite (Nat2Z.inj_add (pos64 t (AguaL.tier0 a)) 1) in Disp. lia.
  - change (disp32 g + 0 = dlen t (pos64 t (AguaL.tier0 a))) in Disp.
    rewrite Z.add_0_r in Disp. exact Disp.
Qed.

Fixpoint groupsMatch t off (gs : list CapGroup) (ss : list capacitySlot) : Prop :=
  match gs, ss with
  | [], [] => True
  | g::rest, s::tail =>
      slotMatches t off g s /\ groupsMatch t (off + groupWidth g)%nat rest tail
  | _, _ => False
  end.

Definition slotCheck t (off : nat) g s :=
  Bool.eqb (highTier g) (AguaL.hi (capacityArray s)) &&
  Bool.eqb (subtract18 g) (capacityCons s) &&
  dom64 t (capacityArray s) &&
  Z.eqb (disp32 g + (if highTier g then 8 else 0)) (dlen t (pos64 t (capacityArray s))) &&
  ((-2147483648 <=? disp32 g) && (disp32 g <? 2147483648)) &&
  ((-2147483648 <=? rel32 g) && (rel32 g <? 2147483648)) &&
  Z.eqb (1825663 + Z.of_nat (off + groupWidth g) + rel32 g) 1763554.
Fixpoint groupsCheck t off (gs : list CapGroup) (ss : list capacitySlot) : bool :=
  match gs, ss with
  | [], [] => true
  | g::rest, s::tail =>
      slotCheck t off g s && groupsCheck t (off + groupWidth g)%nat rest tail
  | _, _ => false
  end.

Lemma slot_check_sound t off g s : slotCheck t off g s = true -> slotMatches t off g s.
Proof.
  unfold slotCheck. rewrite !andb_true_iff, !Bool.eqb_true_iff, !Z.eqb_eq, !Z.leb_le, !Z.ltb_lt.
  intros [[[[[[High Cons] Domain] Disp] DispFit] RelFit] Target].
  constructor; assumption.
Qed.
Theorem groups_check_sound t off gs ss :
  groupsCheck t off gs ss = true -> groupsMatch t off gs ss.
Proof.
  revert off ss. induction gs as [|g gs IH]; intros off [|s ss];
    cbn [groupsCheck groupsMatch]; try discriminate.
  - intros _. exact I.
  - rewrite andb_true_iff. intros [Head Tail]. split.
    + now apply slot_check_sound.
    + now apply IH.
Qed.
End X64CapBodyGroups.
Print Assumptions X64CapBodyGroups.groups_check_sound.
Print Assumptions X64CapBodyGroups.le32_signed.
