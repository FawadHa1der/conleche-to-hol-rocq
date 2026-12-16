(** Derive two concrete output PLT stubs and data words from the
    installed image. The resolver is an arbitrary map indexed by the
    original ELF virtual address of the slot. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64CheckerELFBytes X64ELFMapping X64ELFRelocations X64ELFMainCall
  X64OutputSteps X64OutputFrame X64Resident.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes
  X64CheckerELFBytes X64ELFMapping X64ELFRelocations X64ELFMainCall
  X64OutputSteps X64OutputFrame X64Resident.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64PLTImage.

Definition printfJump := [B 255; B 37; B 50; B 35; B 0; B 0].
Definition putsJump := [B 255; B 37; B 218; B 34; B 0; B 0].

Definition PLTFile f :=
  FileAt f 2629360 printfJump /\ FileAt f 2629536 putsJump.

Definition PLTLoaded b (value : Z -> word) m :=
  BytesAt m (site b 2633456) printfJump /\
  BytesAt m (site b 2633632) putsJump /\
  load 8 m (site b 2642472) = Some (U (value 2642472)) /\
  load 8 m (site b 2642560) = Some (U (value 2642560)).

(** This identifies the slot addresses, relocation type, dynamic symbol
    indices and zero addends using the validated RELA records. *)
Lemma output_rows :
  nth_error (relaEntries relas) 23 = Some (Rela 2642472 7 17 0) /\
  nth_error (relaEntries relas) 34 = Some (Rela 2642560 7 29 0).
Proof.
  rewrite (proj2 (checkRelas_sound relas checker_relas)). split; reflexivity.
Qed.

Lemma output_slots :
  In 2642472 (relocations relas) /\ In 2642560 (relocations relas).
Proof.
  destruct output_rows as [F P]. unfold relocations. split.
  - apply in_map_iff. exists (Rela 2642472 7 17 0). split; [reflexivity|exact (nth_error_In _ _ F)].
  - apply in_map_iff. exists (Rela 2642560 7 29 0). split; [reflexivity|exact (nth_error_In _ _ P)].
Qed.

(** A matching slot wins even in the presence of arbitrary preceding
    relocations. Disjoint later entries cannot overwrite one byte. *)
Lemma relocated_byte slots value old slot va :
  NoDup slots -> In slot slots ->
  (forall other, In other slots -> other <> slot ->
    other + 8 <= slot \/ slot + 8 <= other) ->
  slot <= va < slot + 8 ->
  X64ELFMapping.relocate slots value va old = Some (B (Z.shiftr (U (value slot)) (8*(va-slot)))).
Proof.
  revert old. induction slots as [|head tail IH]; intros old Unique Member Apart Range.
  - contradiction.
  - inversion Unique as [|h t Absent Once]; subst.
    cbn [X64ELFMapping.relocate]. destruct Member as [Eq|Later].
    + subst head. rewrite (inside_yes va slot 8 Range). apply relocate_outside.
      intros other Present.
      assert (Diff : other <> slot) by (intro Eq; subst; contradiction).
      specialize (Apart other (or_intror Present) Diff). lia.
    + apply IH; [exact Once|exact Later| |exact Range].
      intros other InTail. apply Apart. now right.
Qed.

Lemma shifted_byte x i : B (Z.shiftr x (8 * Z.of_nat i)) = byteAt i x.
Proof.
  revert x. induction i as [|i IH]; intro x.
  - change (B (Z.shiftr x 0) = B x). now rewrite Z.shiftr_0_r.
  - cbn [byteAt]. rewrite <- IH, !Z.shiftr_div_pow2 by lia.
    rewrite Nat2Z.inj_succ.
    replace (8 * Z.succ (Z.of_nat i)) with (8 + 8 * Z.of_nat i) by lia.
    rewrite Z.pow_add_r by lia.
    assert (Pow : 0 < 2^(8*Z.of_nat i)) by (apply Z.pow_pos_nonneg; lia).
    rewrite Z.div_div by lia. reflexivity.
Qed.

Local Opaque header dynamic relas relocations.
Theorem retained_slot f text b value old m slot :
  CheckerFile f text -> 0 <= b -> 2642696+b < wordModulus ->
  Resident b (install f b value old) m ->
  In slot (relocations relas) ->
  load 8 m (site b slot) = Some (U (value slot)).
Proof.
  intros FileOK Low High Kept Member.
  destruct (checker_relocations slot Member) as [Lo Hi].
  assert (Cells : forall i, (i < 8)%nat ->
    m (offset (site b slot) i) = Some (byteAt i (U (value slot)))).
  { intros i I. rewrite (advance b slot i _ eq_refl).
    apply Kept; [lia|]. rewrite (installed _ _ _ _ _ _ FileOK), site_value by lia.
    replace (slot + Z.of_nat i + b - b) with (slot + Z.of_nat i) by lia.
    rewrite (relocated_byte _ _ _ slot _ (proj1 checker_slots_separate) Member).
    - replace (slot + Z.of_nat i - slot) with (Z.of_nat i) by lia.
      now rewrite shifted_byte.
    - intros other Present. exact (proj2 checker_slots_separate other slot Present Member).
    - lia. }
  rewrite (@load_cells 8 m (site b slot) (U (value slot)) Cells).
  change (Some (U (value slot) mod wordModulus) = Some (U (value slot))).
  now rewrite Z.mod_small by apply U_range.
Qed.

Lemma retained_plt_bytes f text b value old m a pos xs :
  CheckerFile f text -> 0 <= b -> 2642696+b < wordModulus ->
  Resident b (install f b value old) m ->
  2633170 <= a -> a + Z.of_nat (List.length xs) <= 2633648 ->
  pos = a-4096 -> FileAt f pos xs ->
  BytesAt m (site b a) xs.
Proof.
  intros FileOK Low High Kept Lo Hi Position [_ [_ File]] i x Read.
  assert (Bound : (i < List.length xs)%nat).
  { apply nth_error_Some. rewrite Read. discriminate. }
  rewrite (advance b a i _ eq_refl). apply Kept; [lia|].
  rewrite (installed _ _ _ _ _ _ FileOK), site_value by lia.
  replace (a+Z.of_nat i+b-b) with (a+Z.of_nat i) by lia. rewrite relocate_outside.
  - rewrite executable_mapping by lia.
    replace (a + Z.of_nat i - 4096) with (pos + Z.of_nat i) by lia.
    now rewrite (File _ _ Read).
  - intros slot Member. destruct (checker_writable_slot slot Member); lia.
Qed.

Theorem load_plt f text b value old m :
  CheckerFile f text -> 0 <= b -> 2642696+b < wordModulus ->
  Resident b (install f b value old) m -> PLTFile f ->
  PLTLoaded b value m.
Proof.
  intros FileOK Low High Kept [F P].
  destruct output_slots as [SlotF SlotP].
  split.
  - exact (retained_plt_bytes f text b value old m 2633456 2629360 printfJump
      FileOK Low High Kept ltac:(lia) ltac:(change (2633456+6<=2633648); lia) eq_refl F).
  - split.
    + exact (retained_plt_bytes f text b value old m 2633632 2629536 putsJump
        FileOK Low High Kept ltac:(lia) ltac:(change (2633632+6<=2633648); lia) eq_refl P).
    + split; [exact (retained_slot _ _ _ _ _ _ _ FileOK Low High Kept SlotF)|
        exact (retained_slot _ _ _ _ _ _ _ FileOK Low High Kept SlotP)].
Qed.

End X64PLTImage.
Print Assumptions X64PLTImage.output_rows X64PLTImage.retained_slot X64PLTImage.load_plt.
