(** Current-memory decoding for ca_f_cap_check. The four slot-group
    shapes, five final guards and return epilogue use only the encodings
    below. Relative transfers are checked against their concrete target
    before they are lowered to an X64 label. No guard outcome is assumed.

    Eleven bytes suffice for the longest instruction (CMP memory,imm32).
    A loaded instruction prefix is enough: no mapped lookahead beyond its
    width is required. Series records successive actual fetch equations;
    execution and all condition-code decisions remain in X64.interp. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith
  micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckACapBytes X64CheckModeBytes
  AguaLCompilerLeaf X64CapBodyGroups.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64CheckACapBytes X64CheckModeBytes
  AguaLCompilerLeaf X64CapBodyGroups.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CapBodyBytes.

Definition bodyPC b i := offset (capPC b) i.
Definition abortPC b := W (b + 1763554).
Definition bodyLabels b name :=
  if String.eqb name "ca_abort" then abortPC b
  else if String.eqb name ".Lca_cap_check_0R" then bodyPC b 6610
  else W 0.
Definition bodyConditional b cc target :=
  if eqb target (abortPC b) then Some (JumpIf cc "ca_abort",6%nat) else None.
Definition bodyJump b target :=
  if eqb target (bodyPC b 6610) then Some (Jump ".Lca_cap_check_0R",2%nat) else None.

Definition decodeBody b p (xs : list byte) : option (instruction * nat) :=
  match map UB xs with
  | 72 :: 199 :: 195 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg RBX) (Imm (modeDisp32 a c d e)),7%nat)
  | 72 :: 184 :: a :: c :: d :: e :: f :: g :: h :: i :: _ =>
      Some (Mov64 (Reg RAX)
        (Imm (X64DeclineBytes.littleEndian [a;c;d;e;f;g;h;i])),10%nat)
  | 72 :: 199 :: 193 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg RCX) (Imm (modeDisp32 a c d e)),7%nat)
  | 72 :: 131 :: 225 :: imm :: _ =>
      Some (Bin And (Reg RCX) (Imm (signExtend8 imm)),4%nat)
  | 73 :: 139 :: 140 :: 207 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg RCX)
        (RM (Mem (Addr R15 (Some (RCX,Sc8)) (modeDisp32 a c d e)))),8%nat)
  | 73 :: 139 :: 143 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg RCX) (RM (Mem (slot R15 (modeDisp32 a c d e)))),7%nat)
  | 72 :: 131 :: 233 :: imm :: _ =>
      Some (Bin Sub (Reg RCX) (Imm (signExtend8 imm)),4%nat)
  | 72 :: 57 :: 200 :: _ => Some (Cmp (Reg RAX) (RM (Reg RCX)),3%nat)
  | 73 :: 59 :: 135 :: a :: c :: d :: e :: _ =>
      Some (Cmp (Reg RAX) (RM (Mem (slot R15 (modeDisp32 a c d e)))),7%nat)
  | 15 :: 134 :: a :: c :: d :: e :: _ =>
      bodyConditional b CBE (W (U p + 6 + modeDisp32 a c d e))
  | 15 :: 130 :: a :: c :: d :: e :: _ =>
      bodyConditional b CB (W (U p + 6 + modeDisp32 a c d e))
  | 15 :: 132 :: a :: c :: d :: e :: _ =>
      bodyConditional b CE (W (U p + 6 + modeDisp32 a c d e))
  | 73 :: 129 :: 191 :: a :: c :: d :: e :: f :: g :: h :: i :: _ =>
      Some (Cmp (Mem (slot R15 (modeDisp32 a c d e)))
        (Imm (modeDisp32 f g h i)),11%nat)
  | 73 :: 131 :: 191 :: a :: c :: d :: e :: imm :: _ =>
      Some (Cmp (Mem (slot R15 (modeDisp32 a c d e)))
        (Imm (signExtend8 imm)),8%nat)
  | 72 :: 199 :: 192 :: a :: c :: d :: e :: _ =>
      Some (Mov64 (Reg RAX) (Imm (modeDisp32 a c d e)),7%nat)
  | 72 :: 131 :: 236 :: imm :: _ =>
      Some (Bin Sub (Reg RSP) (Imm (signExtend8 imm)),4%nat)
  | 72 :: 131 :: 196 :: imm :: _ =>
      Some (Bin Add (Reg RSP) (Imm (signExtend8 imm)),4%nat)
  | 235 :: imm :: _ => bodyJump b (W (U p + 2 + signExtend8 imm))
  | 195 :: _ => Some (Ret,1%nat)
  | _ => None
  end.

Definition bodyFetch b m p :=
  match decodeBody b p (currentBytes m p 11) with
  | Some (op,width) => Some (op,offset p width)
  | None => None
  end.
Definition bodyExecutable b m := Executable (bodyLabels b) (bodyFetch b m).
Fixpoint bodyRun b (n : nat) (Q : state -> Prop) (s : state) : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k => All (bodyRun b k Q)
      (execute (bodyExecutable b (dmem (machine s))) s)
  end.

Inductive Series (b : Z) : word -> list (instruction * nat) -> memory -> Prop :=
| series_nil : forall p m, Series b p [] m
| series_cons : forall p op width rest m,
    bodyFetch b m p = Some (op,offset p width) ->
    Series b (offset p width) rest m ->
    Series b p ((op,width)::rest) m.

Lemma series_head b p op width rest m : Series b p ((op,width)::rest) m ->
  bodyFetch b m p = Some (op,offset p width).
Proof. intro Code. inversion Code. assumption. Qed.
Lemma series_tail b p op width rest m : Series b p ((op,width)::rest) m ->
  Series b (offset p width) rest m.
Proof. intro Code. inversion Code. assumption. Qed.

Definition BodyEncoding b p xs op width :=
  List.length xs = width /\ (width <= 11)%nat /\
  forall rest, decodeBody b p (xs ++ rest) = Some (op,width).

Lemma fetch_loaded b m p xs op width :
  BodyEncoding b p xs op width -> BytesAt m p xs ->
  bodyFetch b m p = Some (op,offset p width).
Proof.
  intros [Size [Width Decode]] Loaded.
  destruct (current_prefix 11 _ _ _ Loaded ltac:(rewrite Size; exact Width))
    as [rest Window].
  unfold bodyFetch. now rewrite Window, Decode.
Qed.

Lemma series_prefix b p m xs tail op width ops :
  BodyEncoding b p xs op width -> BytesAt m p (xs ++ tail) ->
  (BytesAt m (offset p width) tail -> Series b (offset p width) ops m) ->
  Series b p ((op,width)::ops) m.
Proof.
  intros Encoding Loaded Next.
  destruct (bytes_split m p xs tail Loaded) as [First Rest].
  constructor.
  - exact (fetch_loaded b m p xs op width Encoding First).
  - rewrite (proj1 Encoding) in Rest. exact (Next Rest).
Qed.

Lemma series_slice b p m xs op width ops :
  BodyEncoding b p (firstn width xs) op width -> BytesAt m p xs ->
  (BytesAt m (offset p width) (skipn width xs) ->
    Series b (offset p width) ops m) ->
  Series b p ((op,width)::ops) m.
Proof.
  intros Encoding Loaded Next.
  eapply series_prefix with (xs:=firstn width xs) (tail:=skipn width xs).
  - exact Encoding.
  - rewrite firstn_skipn. exact Loaded.
  - exact Next.
Qed.

Lemma body_step b n Q d p op width :
  bodyFetch b (dmem d) p = Some (op,offset p width) ->
  All (bodyRun b n Q)
    (interp (bodyLabels b) (offset p width) op d
      (fun t => Done (State t (offset p width))) (fun a t => Done (State t a))) ->
  bodyRun b (Datatypes.S n) Q (State d p).
Proof.
  intros Fetch Next. cbn [bodyRun]. unfold execute, bodyExecutable.
  cbn [fetch machine pc]. rewrite Fetch. exact Next.
Qed.

Lemma series_step b n Q d p op width rest :
  Series b p ((op,width)::rest) (dmem d) ->
  All (bodyRun b n Q)
    (interp (bodyLabels b) (offset p width) op d
      (fun t => Done (State t (offset p width))) (fun a t => Done (State t a))) ->
  bodyRun b (Datatypes.S n) Q (State d p).
Proof.
  intros Code Next. eapply body_step; [exact (series_head b p op width rest _ Code)|exact Next].
Qed.

Lemma body_start b : bodyPC b 0 = capPC b.
Proof. apply offset_zero. Qed.
Lemma body_address b i : bodyPC b i = W (b + 1825663 + Z.of_nat i).
Proof. unfold bodyPC,capPC,offset. now rewrite U_W,W_add_mod. Qed.
Lemma body_relative b i n delta :
  W (U (bodyPC b i) + n + delta) =
    W (b + (1825663 + Z.of_nat i + n + delta)).
Proof.
  rewrite body_address,U_W.
  rewrite <- (Z.add_assoc ((b + 1825663 + Z.of_nat i) mod wordModulus) n delta),W_add_mod.
  f_equal. lia.
Qed.

(** These lemmas bind each instruction shape to its encoded immediate,
    not to an assumed decoded instruction. The signed32 premises come
    directly from slotMatches. *)
Local Ltac literal_encoding :=
  split; [reflexivity|split; [lia|intro rest; reflexivity]].

Lemma reason_encoding b p :
  BodyEncoding b p abortArgBytes (Mov64 (Reg RBX) (Imm 576)) 7.
Proof. literal_encoding. Qed.
Lemma limit_encoding b p z : 0 <= z < wordModulus ->
  BodyEncoding b p (limitBytes z) (Mov64 (Reg RAX) (Imm z)) 10.
Proof.
  intro Fit. split; [reflexivity|split; [lia|intro rest]].
  set (v := X64DeclineBytes.littleEndian (map UB (le64 z))).
  change (Some (Mov64 (Reg RAX) (Imm v),10%nat) =
    Some (Mov64 (Reg RAX) (Imm z),10%nat)).
  assert (Value : v = z) by (unfold v; apply le64_unsigned; exact Fit).
  now rewrite Value.
Qed.
Lemma tier_move_encoding b p :
  BodyEncoding b p (firstn 7 tierBytes) (Mov64 (Reg RCX) (Imm 1)) 7.
Proof. literal_encoding. Qed.
Lemma tier_mask_encoding b p :
  BodyEncoding b p (skipn 7 tierBytes) (Bin And (Reg RCX) (Imm 1)) 4.
Proof. literal_encoding. Qed.
Lemma load_tier_encoding b p z : signed32 z ->
  BodyEncoding b p (loadTierBytes z)
    (Mov64 (Reg RCX) (RM (Mem (Addr R15 (Some (RCX,Sc8)) z)))) 8.
Proof.
  intro Fit. split; [reflexivity|split; [lia|intro rest]].
  set (v := signExtend32 (X64DeclineBytes.littleEndian (map UB (le32 z)))).
  change (Some (Mov64 (Reg RCX) (RM (Mem (Addr R15 (Some (RCX,Sc8)) v))),8%nat) =
    Some (Mov64 (Reg RCX) (RM (Mem (Addr R15 (Some (RCX,Sc8)) z))),8%nat)).
  assert (Value : v = z) by (unfold v; apply le32_signed; exact Fit).
  now rewrite Value.
Qed.
Lemma load_low_encoding b p z : signed32 z ->
  BodyEncoding b p (loadLowBytes z) (Mov64 (Reg RCX) (RM (Mem (slot R15 z)))) 7.
Proof.
  intro Fit. split; [reflexivity|split; [lia|intro rest]].
  set (v := signExtend32 (X64DeclineBytes.littleEndian (map UB (le32 z)))).
  change (Some (Mov64 (Reg RCX) (RM (Mem (slot R15 v))),7%nat) =
    Some (Mov64 (Reg RCX) (RM (Mem (slot R15 z))),7%nat)).
  assert (Value : v = z) by (unfold v; apply le32_signed; exact Fit).
  now rewrite Value.
Qed.
Lemma compare_low_encoding b p z : signed32 z ->
  BodyEncoding b p (cmpLowBytes z) (Cmp (Reg RAX) (RM (Mem (slot R15 z)))) 7.
Proof.
  intro Fit. split; [reflexivity|split; [lia|intro rest]].
  set (v := signExtend32 (X64DeclineBytes.littleEndian (map UB (le32 z)))).
  change (Some (Cmp (Reg RAX) (RM (Mem (slot R15 v))),7%nat) =
    Some (Cmp (Reg RAX) (RM (Mem (slot R15 z))),7%nat)).
  assert (Value : v = z) by (unfold v; apply le32_signed; exact Fit).
  now rewrite Value.
Qed.
Lemma subtract18_encoding b p :
  BodyEncoding b p sub18Bytes (Bin Sub (Reg RCX) (Imm 18)) 4.
Proof. literal_encoding. Qed.
Lemma compare_rcx_encoding b p :
  BodyEncoding b p cmpRCXBytes (Cmp (Reg RAX) (RM (Reg RCX))) 3.
Proof. literal_encoding. Qed.
Lemma branch_encoding b p z : signed32 z ->
  W (U p + 6 + z) = abortPC b ->
  BodyEncoding b p (branchBytes z) (JumpIf CBE "ca_abort") 6.
Proof.
  intros Fit Target. split; [reflexivity|split; [lia|intro rest]].
  change (bodyConditional b CBE (W (U p + 6 +
    signExtend32 (X64DeclineBytes.littleEndian (map UB (le32 z))))) =
    Some (JumpIf CBE "ca_abort",6%nat)).
  rewrite le32_signed by exact Fit. rewrite Target.
  unfold bodyConditional. now rewrite eqb_refl.
Qed.

(** The other two branch conditions occur only in the five final guards.
    The lower-bound CMP uses signed imm32 = 256, while nonzero uses imm8 = 0. *)
Definition bodyMinimumBytes z :=
  [B 73;B 129;B 191] ++ le32 z ++ [B 0;B 1;B 0;B 0].
Definition bodyNonzeroBytes z := [B 73;B 131;B 191] ++ le32 z ++ [B 0].
Definition bodyBelowBytes z := [B 15;B 130] ++ le32 z.
Definition bodyEqualBytes z := [B 15;B 132] ++ le32 z.

Lemma minimum_encoding b p z : signed32 z ->
  BodyEncoding b p (bodyMinimumBytes z) (Cmp (Mem (slot R15 z)) (Imm 256)) 11.
Proof.
  intro Fit. split; [reflexivity|split; [lia|intro rest]].
  set (v := signExtend32 (X64DeclineBytes.littleEndian (map UB (le32 z)))).
  change (Some (Cmp (Mem (slot R15 v)) (Imm 256),11%nat) =
    Some (Cmp (Mem (slot R15 z)) (Imm 256),11%nat)).
  assert (Value : v = z) by (unfold v; apply le32_signed; exact Fit).
  now rewrite Value.
Qed.
Lemma nonzero_encoding b p z : signed32 z ->
  BodyEncoding b p (bodyNonzeroBytes z) (Cmp (Mem (slot R15 z)) (Imm 0)) 8.
Proof.
  intro Fit. split; [reflexivity|split; [lia|intro rest]].
  set (v := signExtend32 (X64DeclineBytes.littleEndian (map UB (le32 z)))).
  change (Some (Cmp (Mem (slot R15 v)) (Imm 0),8%nat) =
    Some (Cmp (Mem (slot R15 z)) (Imm 0),8%nat)).
  assert (Value : v = z) by (unfold v; apply le32_signed; exact Fit).
  now rewrite Value.
Qed.
Lemma below_encoding b p z : signed32 z ->
  W (U p + 6 + z) = abortPC b ->
  BodyEncoding b p (bodyBelowBytes z) (JumpIf CB "ca_abort") 6.
Proof.
  intros Fit Target. split; [reflexivity|split; [lia|intro rest]].
  change (bodyConditional b CB (W (U p + 6 +
    signExtend32 (X64DeclineBytes.littleEndian (map UB (le32 z))))) =
    Some (JumpIf CB "ca_abort",6%nat)).
  rewrite le32_signed by exact Fit. rewrite Target.
  unfold bodyConditional. now rewrite eqb_refl.
Qed.
Lemma equal_encoding b p z : signed32 z ->
  W (U p + 6 + z) = abortPC b ->
  BodyEncoding b p (bodyEqualBytes z) (JumpIf CE "ca_abort") 6.
Proof.
  intros Fit Target. split; [reflexivity|split; [lia|intro rest]].
  change (bodyConditional b CE (W (U p + 6 +
    signExtend32 (X64DeclineBytes.littleEndian (map UB (le32 z))))) =
    Some (JumpIf CE "ca_abort",6%nat)).
  rewrite le32_signed by exact Fit. rewrite Target.
  unfold bodyConditional. now rewrite eqb_refl.
Qed.

Definition bodyEntryBytes := [B 72;B 131;B 236;B 8].
Definition bodyZeroBytes := [B 72;B 199;B 192;B 0;B 0;B 0;B 0].
Definition bodySkipBytes := [B 235;B 7].
Definition bodyRestoreBytes := [B 72;B 131;B 196;B 8].
Definition bodyRetBytes := [B 195].
Lemma entry_encoding b p : BodyEncoding b p bodyEntryBytes (Bin Sub (Reg RSP) (Imm 8)) 4.
Proof. literal_encoding. Qed.
Lemma zero_encoding b p : BodyEncoding b p bodyZeroBytes (Mov64 (Reg RAX) (Imm 0)) 7.
Proof. literal_encoding. Qed.
Lemma restore_encoding b p : BodyEncoding b p bodyRestoreBytes (Bin Add (Reg RSP) (Imm 8)) 4.
Proof. literal_encoding. Qed.
Lemma return_encoding b p : BodyEncoding b p bodyRetBytes Ret 1.
Proof. literal_encoding. Qed.
Lemma skip_encoding b :
  BodyEncoding b (bodyPC b 6601) bodySkipBytes (Jump ".Lca_cap_check_0R") 2.
Proof.
  split; [reflexivity|split; [lia|intro rest]].
  change (bodyJump b (W (U (bodyPC b 6601) + 2 + 7)) =
    Some (Jump ".Lca_cap_check_0R",2%nat)).
  rewrite body_relative.
  change (bodyJump b (W (b + 1832273)) = Some (Jump ".Lca_cap_check_0R",2%nat)).
  assert (Target : bodyPC b 6610 = W (b + 1832273)).
  { rewrite body_address. change (W (b + 1825663 + 6610) = W (b + 1832273)).
    f_equal. lia. }
  rewrite <- Target.
  unfold bodyJump. now rewrite eqb_refl.
Qed.

Lemma offset_relative p i width delta :
  W (U (offset p i) + Z.of_nat width + delta) =
    W (U p + Z.of_nat (i + width) + delta).
Proof.
  unfold offset. rewrite U_W.
  rewrite <- (Z.add_assoc ((U p + Z.of_nat i) mod wordModulus)
    (Z.of_nat width) delta),W_add_mod.
  f_equal. rewrite Nat2Z.inj_add. lia.
Qed.

(** Consume only the next loaded prefix. All four cases finish by checking
    the signed JBE target at the end of the actual emitted group. *)
Local Ltac consume_with encoding :=
  cbn [List.app];
  lazymatch goal with
  | Loaded : BytesAt ?m ?p ?xs |- Series ?b ?p ((?op,?width)::?ops) ?m =>
      eapply (series_slice b p m xs op width ops);
        [eapply encoding; eassumption|exact Loaded|intro]
  end.
Local Ltac finish_group :=
  eapply series_cons;
  [eapply fetch_loaded;
    [eapply branch_encoding;
      [eassumption|rewrite !offset_add; rewrite (offset_relative _ _ 6 _); eassumption]
    |eassumption]
  |constructor].

Theorem group_series b p g m :
  signed32 (disp32 g) -> signed32 (rel32 g) ->
  W (U p + Z.of_nat (groupWidth g) + rel32 g) = abortPC b ->
  BytesAt m p (groupBytes g) -> Series b p (groupInstructions g) m.
Proof.
  intros Disp Rel Target Loaded. pose proof (group_limit_range g) as Limit.
  destruct g as [high cons disp rel]. destruct high,cons;
    cbn [groupBytes groupInstructions groupWidth groupLimit operandBytes operandInstructions
      highTier subtract18 disp32 rel32] in Disp,Rel,Target,Limit,Loaded |- *.
  all: unfold groupInstructions, operandInstructions; cbn [highTier subtract18 disp32 groupLimit List.app].
  all: consume_with reason_encoding; consume_with limit_encoding.
  - consume_with tier_move_encoding. consume_with tier_mask_encoding.
    consume_with load_tier_encoding. consume_with subtract18_encoding.
    consume_with compare_rcx_encoding. finish_group.
  - consume_with tier_move_encoding. consume_with tier_mask_encoding.
    consume_with load_tier_encoding. consume_with compare_rcx_encoding. finish_group.
  - consume_with load_low_encoding. consume_with subtract18_encoding.
    consume_with compare_rcx_encoding. finish_group.
  - consume_with compare_low_encoding. finish_group.
Qed.

Corollary slot_series b t off g s m :
  slotMatches t off g s -> BytesAt m (bodyPC b off) (groupBytes g) ->
  Series b (bodyPC b off) (groupInstructions g) m.
Proof.
  intros Match Loaded. apply group_series.
  - exact (sm_disp_fit t off g s Match).
  - exact (sm_rel_fit t off g s Match).
  - rewrite body_relative. unfold abortPC. f_equal.
    pose proof (sm_target t off g s Match) as Target.
    rewrite Nat2Z.inj_add in Target. lia.
  - exact Loaded.
Qed.

End X64CapBodyBytes.
Print Assumptions X64CapBodyBytes.fetch_loaded.
Print Assumptions X64CapBodyBytes.body_step.
Print Assumptions X64CapBodyBytes.slot_series.
