(** A byte-level model for this ELF64 PIE. File bytes use mathematical
    offsets. The file includes the entire file-backed extent of each
    segment. Zero-filled tails are distinct from the bytes of the file.
    A resolver supplies arbitrary 64-bit values for the dynamic slots.
    Nothing here assumes a system loader or symbol resolver is correct. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64CheckerELFBytes X64ELFSegments X64ELFRelocations.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes
  X64CheckerELFBytes X64ELFSegments X64ELFRelocations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64ELFMapping.

Record file := File { extent : Z; octet : Z -> byte }.
Definition FileAt (f : file) (pos : Z) (xs : list byte) :=
  0 <= pos /\ pos + Z.of_nat (List.length xs) <= extent f /\
  forall i x, nth_error xs i = Some x -> octet f (pos + Z.of_nat i) = x.

Fixpoint region (f : file) pos count :=
  match count with
  | O => []
  | Datatypes.S n => octet f pos :: region f (pos + 1) n
  end.

Lemma region_exact f pos xs :
  FileAt f pos xs -> region f pos (List.length xs) = xs.
Proof.
  intros [_ [_ At]]. revert pos At.
  induction xs as [|b xs IH]; intros pos At; [reflexivity|].
  cbn [List.length region]. f_equal.
  - specialize (At O b eq_refl). now rewrite Z.add_0_r in At.
  - apply IH. intros i x Hit. specialize (At (Datatypes.S i) x Hit).
    rewrite Nat2Z.inj_succ in At.
    replace (pos + 1 + Z.of_nat i) with (pos + Z.succ (Z.of_nat i)) by lia.
    exact At.
Qed.

Definition inside (va lo len : Z) := (lo <=? va) && (va <? lo + len).

Lemma inside_yes va lo len : lo <= va < lo + len -> inside va lo len = true.
Proof. unfold inside. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. trivial. Qed.
Lemma inside_no va lo len : va < lo \/ lo + len <= va -> inside va lo len = false.
Proof. unfold inside. rewrite andb_false_iff, Z.leb_gt, Z.ltb_ge. trivial. Qed.

Fixpoint mapByte (segs : list segment) (f : file) (va : Z) (old : option byte) :=
  match segs with
  | [] => old
  | s :: tail =>
    if inside va (X64ELFSegments.address s) (memSize s) then
      let delta := va - X64ELFSegments.address s in
      if delta <? fileSize s then Some (octet f (fileOffset s + delta)) else Some (B 0)
    else mapByte tail f va old
  end.

Fixpoint relocate (slots : list Z) (value : Z -> word) (va : Z) (old : option byte) :=
  match slots with
  | [] => old
  | slot :: tail =>
    let now := if inside va slot 8 then
      Some (B (Z.shiftr (U (value slot)) (8 * (va - slot)))) else old in
    relocate tail value va now
  end.

Lemma relocate_outside slots value va old :
  (forall slot, In slot slots -> va < slot \/ slot + 8 <= va) ->
  relocate slots value va old = old.
Proof.
  induction slots as [|slot rest IH]; intro Outside; [reflexivity|].
  cbn [relocate]. rewrite (inside_no _ _ _ (Outside slot (or_introl eq_refl))).
  apply IH. intros other InRest. now apply Outside, or_intror.
Qed.

Lemma text_mapping f va old :
  1500476 <= va < 2633170 ->
  mapByte (loads header) f va old = Some (octet f (va - 4096)).
Proof.
  intro Text. rewrite checker_loads.
  cbn [mapByte X64ELFSegments.address fileOffset memSize fileSize].
  rewrite (inside_no va 0 1493968 ltac:(lia)),
    (inside_yes va 1498064 1135584 ltac:(lia)),
    (proj2 (Z.ltb_lt (va - 1498064) 1135584) ltac:(lia)).
  replace (1493968 + (va - 1498064)) with (va - 4096) by lia. reflexivity.
Qed.

Lemma unmapped f va old :
  va < 0 \/ 2642696 <= va ->
  mapByte (loads header) f va old = old.
Proof.
  intro Outside. rewrite checker_loads.
  cbn [mapByte X64ELFSegments.address memSize].
  rewrite (inside_no va 0 1493968 ltac:(lia)),
    (inside_no va 1498064 1135584 ltac:(lia)),
    (inside_no va 2637744 4176 ltac:(lia)),
    (inside_no va 2642320 376 ltac:(lia)).
  reflexivity.
Qed.

(** This specialization supports exactly the metadata locations in the
    validated artifact. It reads the segment table from the header and
    takes relocation destinations from the extracted RELA records. *)
Definition install (f : file) bias value (old : memory) : memory :=
  let h := region f 0 680 in
  let dyn := region f 2629568 416 in
  let rs := region f 1984 840 in
  if (extent f =? 2711704) && headerOK h && checkDynamic dyn && checkRelas rs
  then fun p =>
    let va := U p - bias in
    relocate (relocations rs) value va (mapByte (loads h) f va (old p))
  else fun _ => None.

Record CheckerFile (f : file) (text : list byte) : Prop := {
  exact_extent : extent f = 2711704;
  file_header : FileAt f 0 header;
  file_dynamic : FileAt f 2629568 dynamic;
  file_relas : FileAt f 1984 relas;
  file_text : FileAt f 1496380 text
}.

Lemma installed f text bias value old p :
  CheckerFile f text ->
  install f bias value old p =
    relocate (relocations relas) value (U p - bias)
      (mapByte (loads header) f (U p - bias) (old p)).
Proof.
  intros [Size Head Dyn Rels _].
  pose proof (region_exact _ _ _ Head) as Header.
  pose proof (region_exact _ _ _ Dyn) as Dynamic.
  pose proof (region_exact _ _ _ Rels) as Relas.
  assert (Hlen : List.length header = 680%nat) by (vm_compute; reflexivity).
  assert (Dlen : List.length dynamic = 416%nat) by (vm_compute; reflexivity).
  assert (Rlen : List.length relas = 840%nat) by (vm_compute; reflexivity).
  rewrite Hlen in Header. rewrite Dlen in Dynamic. rewrite Rlen in Relas.
  unfold install. rewrite Size, Z.eqb_refl, Header, Dynamic, Relas,
    checker_header, checker_dynamic_table, checker_relas. reflexivity.
Qed.

Local Opaque header dynamic relas loads relocations.

Theorem installed_text f text bias value old :
  CheckerFile f text ->
  Z.of_nat (List.length text) = 1132694 ->
  0 <= bias -> 2642696 + bias < wordModulus ->
  BytesAt (install f bias value old) (W (1500476 + bias)) text.
Proof.
  intros FileOK Size Lo Hi i x Read.
  assert (Bound : (i < List.length text)%nat).
  { apply nth_error_Some. rewrite Read. discriminate. }
  rewrite (installed _ _ _ _ _ _ FileOK).
  unfold offset. rewrite (U_W (1500476 + bias)), W_add_mod.
  rewrite (U_W (1500476 + bias + Z.of_nat i)), Z.mod_small by lia.
  rewrite relocate_outside.
  - rewrite text_mapping by lia.
    replace (1500476 + bias + Z.of_nat i - bias - 4096)
      with (1496380 + Z.of_nat i) by lia.
    exact (f_equal (@Some byte) (proj2 (proj2 (file_text _ _ FileOK)) i x Read)).
  - intros slot Present. pose proof (checker_relocations slot Present). lia.
Qed.

Theorem installed_outside f text bias value old p :
  CheckerFile f text -> U p < bias \/ 2642696 + bias <= U p ->
  install f bias value old p = old p.
Proof.
  intros FileOK Outside. rewrite (installed _ _ _ _ _ _ FileOK), relocate_outside.
  - apply unmapped. lia.
  - intros slot Present. pose proof (checker_relocations slot Present). lia.
Qed.

End X64ELFMapping.
Print Assumptions X64ELFMapping.installed_text.
Print Assumptions X64ELFMapping.installed_outside.
