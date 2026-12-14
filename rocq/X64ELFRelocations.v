(** ELF64 dynamic entries and relocation slots for the checker PIE.
    The two adjacent RELA ranges are file-backed in the first PT_LOAD,
    where the file offsets equal the virtual addresses. Resolve values
    separately from determining exactly which bytes may be overwritten. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool
  micromega.Lia.
From ConLeche Require Import X64Words X64CheckerELFBytes X64ELFSegments.
Import ListNotations X64Words X64CheckerELFBytes X64ELFSegments.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ELFRelocations.

Definition dynamicEntries (bs : list byte) : list (Z * Z) :=
  map (fun i => (field bs (16 * i)%nat 8, field bs (16 * i + 8)%nat 8))
    (seq 0 (List.length bs / 16)%nat).

Fixpoint dynamicValue (tag : Z) (entries : list (Z * Z)) : option Z :=
  match entries with
  | [] => None
  | (id,v) :: rest =>
      if id =? 0 then None else
      if id =? tag then Some v else dynamicValue tag rest
  end.

(** The complete PT_DYNAMIC in tag order, including its terminator. *)
Definition expectedDynamic : list (Z * Z) :=
  [(1,290); (1879048187,134217728); (21,0);
   (7,1984); (8,216); (9,24); (1879048185,3);
   (23,2200); (2,624); (3,2642336); (20,7);
   (6,744); (11,24); (5,1636); (10,345); (1879047925,1608);
   (25,2637744); (27,8); (26,2637752); (28,8);
   (12,2633172); (13,2633196); (1879048176,1464);
   (1879048190,1524); (1879048191,1); (0,0)].

Record relaEntry := Rela {
  relaOffset : Z;
  relaKind : Z;
  relaSymbol : Z;
  relaAddend : Z
}.

(** In little-endian r_info the relocation kind occupies the low 32
    bits and the symbol index the high 32 bits. r_addend is signed. *)
Definition readRela (bs : list byte) (i : nat) :=
  let atByte := (24 * i)%nat in
  let addend := field bs (atByte + 16)%nat 8 in
  Rela (field bs atByte 8)
    (field bs (atByte + 8)%nat 4) (field bs (atByte + 12)%nat 4)
    (if addend <? halfModulus then addend else addend - wordModulus).

Definition relaEntries (bs : list byte) : list relaEntry :=
  map (readRela bs) (seq 0 (List.length bs / 24)%nat).
Definition relocations (bs : list byte) : list Z := map relaOffset (relaEntries bs).

(** .rela.dyn starts at 0x7c0 with three R_X86_64_RELATIVE entries,
    followed by the six R_X86_64_GLOB_DAT entries. *)
Definition expectedDynRelas :=
  [Rela 2637744 8 0 1498112; Rela 2637752 8 0 1498176; Rela 2642328 8 0 2642328;
   Rela 2638176 6 1 0; Rela 2638184 6 2 0; Rela 2638192 6 3 0;
   Rela 2638200 6 4 0; Rela 2638208 6 5 0; Rela 2638216 6 18 0].

(** .rela.plt starts at 0x898. Its 26 R_X86_64_JUMP_SLOT entries
    begin three words above DT_PLTGOT. Symbol 18 is already in .rela.dyn. *)
Definition expectedPltRelas :=
  map (fun i =>
    let j := Z.of_nat i in
    Rela (2642336 + 24 + 8 * j) 7 (if j <? 15 then j + 3 else j + 4) 0)
    (seq 0 26).

Definition dynamicEq (x y : Z * Z) : {x = y} + {x <> y}.
Proof. decide equality; apply Z.eq_dec. Defined.
Definition relaEq (x y : relaEntry) : {x = y} + {x <> y}.
Proof. decide equality; apply Z.eq_dec. Defined.

(** Check the exact lengths as well as the decoded records. Neither an
    incomplete last entry nor trailing bytes are permitted by the guards. *)
Definition checkDynamic (bs : list byte) : bool :=
  Nat.eqb (List.length bs) 416 &&
  (if list_eq_dec dynamicEq (dynamicEntries bs) expectedDynamic then true else false).
Definition checkRelas (bs : list byte) : bool :=
  Nat.eqb (List.length bs) 840 &&
  (if list_eq_dec relaEq (relaEntries bs) (expectedDynRelas ++ expectedPltRelas)
   then true else false).

Lemma checkDynamic_sound bs : checkDynamic bs = true ->
  List.length bs = 416%nat /\ dynamicEntries bs = expectedDynamic.
Proof.
  unfold checkDynamic. rewrite andb_true_iff, Nat.eqb_eq.
  destruct (list_eq_dec dynamicEq (dynamicEntries bs) expectedDynamic);
    intros [Len Equal]; [now split|discriminate].
Qed.
Lemma checkRelas_sound bs : checkRelas bs = true ->
  List.length bs = 840%nat /\ relaEntries bs = expectedDynRelas ++ expectedPltRelas.
Proof.
  unfold checkRelas. rewrite andb_true_iff, Nat.eqb_eq.
  destruct (list_eq_dec relaEq (relaEntries bs) (expectedDynRelas ++ expectedPltRelas));
    intros [Len Equal]; [now split|discriminate].
Qed.

Theorem checker_dynamic_table : checkDynamic dynamic = true.
Proof. vm_compute. reflexivity. Qed.
Theorem checker_relas : checkRelas relas = true.
Proof. vm_compute. reflexivity. Qed.

Theorem checkRelas_offsets bs :
  checkRelas bs = true -> relocations bs = relocations relas.
Proof.
  intro Check. unfold relocations.
  rewrite (proj2 (checkRelas_sound bs Check)), (proj2 (checkRelas_sound relas checker_relas)).
  reflexivity.
Qed.

(** DT_RELA, DT_RELASZ, DT_RELAENT and DT_RELACOUNT describe the
    initial table. DT_JMPREL, DT_PLTRELSZ and DT_PLTREL describe the
    remainder. There are no DT_REL, DT_RELR or DT_TEXTREL entries. *)
Theorem checker_rela_layout :
  let tag := fun t => dynamicValue t (dynamicEntries dynamic) in
  tag 7 = Some 1984 /\ tag 8 = Some (9 * 24) /\ tag 9 = Some 24 /\
  tag 1879048185 = Some 3 /\ tag 23 = Some (1984 + 9 * 24) /\
  tag 2 = Some (26 * 24) /\ tag 20 = Some 7 /\ tag 3 = Some 2642336 /\
  tag 17 = None /\ tag 36 = None /\ tag 22 = None /\
  Z.of_nat (List.length relas) = 9 * 24 + 26 * 24 /\
  relaEntries (firstn 216 relas) = expectedDynRelas /\
  relaEntries (skipn 216 relas) = expectedPltRelas.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem checker_rela_kinds :
  List.length (relocations relas) = 35%nat /\
  map relaKind (relaEntries relas) = repeat 8 3 ++ repeat 6 6 ++ repeat 7 26.
Proof. vm_compute. split; reflexivity. Qed.

(** Each whole eight-byte slot belongs to the file-backed part of one
    of the two writable PT_LOAD segments. *)
Definition writableSlot (off : Z) :=
  ((2637744 <=? off) && (off + 8 <=? 2638224)) ||
  ((2642320 <=? off) && (off + 8 <=? 2642568)).

Theorem checker_writable_slot off : In off (relocations relas) ->
  (2637744 <= off /\ off + 8 <= 2638224) \/
  (2642320 <= off /\ off + 8 <= 2642568).
Proof.
  intro Member.
  assert (All : forallb writableSlot (relocations relas) = true) by (vm_compute; reflexivity).
  apply forallb_forall with (x:=off) in All; [|exact Member].
  unfold writableSlot in All. now rewrite orb_true_iff, !andb_true_iff, !Z.leb_le in All.
Qed.

Theorem checker_relocations : forall off, In off (relocations relas) ->
  2633170 <= off /\ off + 8 <= 2642696.
Proof. intros off Member. destruct (checker_writable_slot off Member); lia. Qed.

Theorem checker_slot_segment off : In off (relocations relas) ->
  exists s, In s (loads header) /\ flags s = 6 /\
    address s <= off /\ off + 8 <= address s + fileSize s /\ fileSize s <= memSize s.
Proof.
  intro Member. rewrite checker_loads.
  destruct (checker_writable_slot off Member) as [[Lo Hi]|[Lo Hi]].
  - exists (Segment 2629552 2637744 480 4176 6).
    split; [right; right; left; reflexivity|].
    cbn [flags address fileSize memSize]. lia.
  - exists (Segment 2630032 2642320 248 376 6).
    split; [right; right; right; left; reflexivity|].
    cbn [flags address fileSize memSize]. lia.
Qed.

Definition separateSlots (x y : Z) := (x + 8 <=? y) || (y + 8 <=? x).
Fixpoint slotsSeparated (xs : list Z) :=
  match xs with
  | [] => true
  | x :: rest => forallb (separateSlots x) rest && slotsSeparated rest
  end.

Lemma slotsSeparated_sound xs : slotsSeparated xs = true ->
  NoDup xs /\ forall x y, In x xs -> In y xs -> x <> y -> x + 8 <= y \/ y + 8 <= x.
Proof.
  induction xs as [|h xs IH].
  - intro Check. split; [constructor|intros x y Empty; contradiction].
  - cbn [slotsSeparated]. rewrite andb_true_iff, forallb_forall.
    intros [Head Tail]. destruct (IH Tail) as [Unique Pair].
    assert (Outside : forall x, In x xs -> h + 8 <= x \/ x + 8 <= h).
    { intros x Member. specialize (Head x Member). unfold separateSlots in Head.
      now rewrite orb_true_iff, !Z.leb_le in Head. }
    split.
    + constructor; [intro Bad; specialize (Outside h Bad); lia|exact Unique].
    + intros x y [Ex|X] [Ey|Y] Diff.
      * congruence.
      * subst x. exact (Outside y Y).
      * subst y. specialize (Outside x X). tauto.
      * exact (Pair x y X Y Diff).
Qed.

Theorem checker_slots_separate :
  NoDup (relocations relas) /\
  forall x y, In x (relocations relas) -> In y (relocations relas) ->
    x <> y -> x + 8 <= y \/ y + 8 <= x.
Proof. apply slotsSeparated_sound. vm_compute. reflexivity. Qed.

End X64ELFRelocations.
Print Assumptions X64ELFRelocations.checker_dynamic_table.
Print Assumptions X64ELFRelocations.checker_relas.
Print Assumptions X64ELFRelocations.checkRelas_offsets.
Print Assumptions X64ELFRelocations.checker_rela_layout.
Print Assumptions X64ELFRelocations.checker_rela_kinds.
Print Assumptions X64ELFRelocations.checker_relocations.
Print Assumptions X64ELFRelocations.checker_slot_segment.
Print Assumptions X64ELFRelocations.checker_slots_separate.
