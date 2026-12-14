(** ELF64 program headers for the linked Linux checker.
    The supplied bytes end immediately after the program header table.
    Segment contents and relocations are checked separately. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64DecodeRM X64CheckerELFBytes.
Import ListNotations X64Words X64CheckerELFBytes.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ELFSegments.

(** [unsignedLE] recursively reads the low byte first using [UB]. All
    genuine values are unsigned, so -1 distinguishes a missing field. *)
Definition field (bs : list byte) (off size : nat) : Z :=
  if Nat.leb (off + size) (List.length bs) then
    match X64DecodeRM.unsignedLE size (skipn off bs) with
    | Some value => value
    | None => -1
    end
  else -1.

Lemma field_outside bs off size :
  (List.length bs < off + size)%nat -> field bs off size = -1.
Proof. intro Short. unfold field. apply Nat.leb_gt in Short. now rewrite Short. Qed.

Record segment := Segment {
  fileOffset : Z;
  address : Z;
  fileSize : Z;
  memSize : Z;
  flags : Z
}.

(** Bound the table before converting the file offset or count to nat.
    ELF64 program headers are 56 bytes, with p_flags before p_offset. *)
Definition programOffsets (bs : list byte) : list nat :=
  let base := field bs 32 8 in
  let stride := field bs 54 2 in
  let count := field bs 56 2 in
  if (64 <=? base) && (stride =? 56) && (0 <=? count) &&
     (base + count * stride <=? Z.of_nat (List.length bs)) then
    map (fun i => Z.to_nat (base + Z.of_nat i * stride)) (seq 0 (Z.to_nat count))
  else [].

Definition offsetsOf (bs : list byte) (kind : Z) :=
  filter (fun off => field bs off 4 =? kind) (programOffsets bs).

Definition readSegment (bs : list byte) (off : nat) : segment :=
  Segment (field bs (off + 8) 8) (field bs (off + 16) 8)
          (field bs (off + 32) 8) (field bs (off + 40) 8) (field bs (off + 4) 4).

Definition loads (bs : list byte) : list segment :=
  map (readSegment bs) (offsetsOf bs 1).
Definition dynamics (bs : list byte) : list segment :=
  map (readSegment bs) (offsetsOf bs 2).

Definition loadHeaderOK bs off :=
  let s := readSegment bs off in
  (field bs (off + 48) 8 =? 4096) &&
  (fileOffset s mod 4096 =? address s mod 4096) &&
  (field bs (off + 24) 8 =? address s) &&
  (fileSize s <=? memSize s) &&
  (fileOffset s + fileSize s <=? 2711704).

Definition dynamicHeaderOK bs :=
  match offsetsOf bs 2 with
  | [off] =>
    let s := readSegment bs off in
    (Z.of_nat off =? 400) && (fileOffset s =? 2629568) &&
    (address s =? 2637760) && (field bs (off + 24) 8 =? address s) &&
    (fileSize s =? 416) && (memSize s =? 416) &&
    (flags s =? 6) && (field bs (off + 48) 8 =? 8)
  | _ => false
  end.

(** Magic, ELFCLASS64, ELFDATA2LSB, System V ABI, ET_DYN, EM_X86_64,
    entry point, program and section tables of the pinned checker. *)
Definition headerOK (bs : list byte) : bool :=
  (field bs 0 4 =? 1179403647) &&
  (field bs 4 1 =? 2) && (field bs 5 1 =? 1) && (field bs 6 1 =? 1) &&
  (field bs 7 1 =? 0) && (field bs 8 8 =? 0) &&
  (field bs 16 2 =? 3) && (field bs 18 2 =? 62) && (field bs 20 4 =? 1) &&
  (field bs 24 8 =? 1498064) && (field bs 32 8 =? 64) && (field bs 40 8 =? 2709848) &&
  (field bs 48 4 =? 0) && (field bs 52 2 =? 64) &&
  (field bs 54 2 =? 56) && (field bs 56 2 =? 11) &&
  (field bs 58 2 =? 64) && (field bs 60 2 =? 29) && (field bs 62 2 =? 27) &&
  (field bs 32 8 + field bs 54 2 * field bs 56 2 =? Z.of_nat (List.length bs)) &&
  (field bs 40 8 + field bs 58 2 * field bs 60 2 =? 2711704) &&
  Nat.eqb (List.length (offsetsOf bs 1)) 4 &&
  forallb (loadHeaderOK bs) (offsetsOf bs 1) && dynamicHeaderOK bs.

Lemma checker_header : headerOK header = true.
Proof. vm_compute; reflexivity. Qed.

Lemma checker_loads : loads header =
  [Segment 0 0 1493968 1493968 4;
   Segment 1493968 1498064 1135584 1135584 5;
   Segment 2629552 2637744 480 4176 6;
   Segment 2630032 2642320 248 376 6].
Proof. vm_compute; reflexivity. Qed.

Lemma checker_dynamic : dynamics header = [Segment 2629568 2637760 416 416 6].
Proof. vm_compute; reflexivity. Qed.

End X64ELFSegments.
Print Assumptions X64ELFSegments.checker_header.
Print Assumptions X64ELFSegments.checker_loads.
Print Assumptions X64ELFSegments.checker_dynamic.
