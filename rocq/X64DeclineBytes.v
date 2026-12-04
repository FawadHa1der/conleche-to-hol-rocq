(** SOURCE DRAFT: not compiled or kernel accepted.

    A bounded byte-backed executable for the small-region decline path of
    the actual Linux PIE, SHA256
    1f435d5f40e0648523c830f0c00c7e3c788df4f9b315cf17f76f24965f1fa9a6.
    The 140 bytes start at ELF virtual address 0x198f36 (ca_start); the
    decline block starts at offset125. The image SHA256 is
    ed0500e3f9b4e5d361428de03b06276a344e0ec234a509970e1142ec7237796a.

    The decoder implements only the five encodings required by the six
    executed instructions. Unimplemented encodings fail closed. Immediate
    fields are decoded little-endian, C7 immediates sign-extend from32 bits,
    and JB's signed displacement is added to its successor address. The
    branch is lowered to the existing symbolic instruction only after
    checking its concrete destination against the concrete image label.

    No Host or decoded-instruction equality is an endpoint premise. This
    proves behavior in the existing Rocq scalar semantics, not that Intel/
    AMD hardware, an ELF loader, Linux mappings or the C harness implement
    those semantics. Code is an immutable image separate from data memory.
    Only the small-region path is covered; no ACCEPT result is claimed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool
  Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Abi.
Import ListNotations X64Words X64 X64Proofs X64Abi.
Open Scope string_scope.
Open Scope Z_scope.
Set Implicit Arguments.
Module X64DeclineBytes.

Definition imageBytes : list Z := [
  72; 184; 16; 0; 0; 0; 176; 5; 0; 0; 73; 57; 193; 114; 110; 72; 184; 0; 0; 0;
  0; 176; 5; 0; 0; 76; 1; 192; 76; 137; 56; 65; 91; 76; 137; 88; 8; 77; 137; 199;
  73; 185; 0; 0; 0; 0; 176; 5; 0; 0; 232; 245; 85; 253; 255; 72; 131; 250; 0; 117;
  36; 72; 185; 0; 0; 0; 0; 0; 0; 0; 128; 72; 57; 200; 114; 21; 72; 41; 200; 72;
  137; 194; 72; 199; 198; 0; 0; 0; 0; 77; 137; 248; 232; 19; 168; 254; 255; 72; 137; 193;
  72; 184; 0; 0; 0; 0; 176; 5; 0; 0; 76; 1; 248; 72; 139; 112; 8; 76; 139; 56;
  72; 137; 200; 86; 195; 72; 199; 192; 0; 0; 0; 0; 72; 199; 194; 1; 0; 0; 0; 195].

Definition byteValid z := (0 <=? z) && (z <? 256).
Fixpoint littleEndian (xs : list Z) : Z :=
  match xs with [] => 0 | x::tail => x + 256 * littleEndian tail end.
Definition readImmediate (n : nat) (xs : list Z) : option Z :=
  let prefix := firstn n xs in
  if Nat.eqb (List.length prefix) n && forallb byteValid prefix
  then Some (littleEndian prefix) else None.
Definition signExtend8 z := if z <? 128 then z else z - 256.
Definition signExtend32 z := if z <? 2147483648 then z else z - 4294967296.

Inductive decoded :=
| Plain : instruction -> nat -> decoded
| RelativeBelow : Z -> nat -> decoded.

Definition decodeSmall (xs : list Z) : option decoded :=
  match xs with
  | [] => None
  | first::tail =>
    if first =? 195 then Some (Plain Ret 1) else
    match tail with
    | [] => None
    | second::rest =>
      if first =? 114 then
        if byteValid second then Some (RelativeBelow (signExtend8 second) 2) else None
      else if (first =? 72) && (second =? 184) then
        match readImmediate 8 rest with
        | Some imm => Some (Plain (Mov64 (Reg RAX) (Imm imm)) 10)
        | None => None
        end
      else match rest with
      | [] => None
      | modrm::imm =>
        if (first =? 73) && (second =? 57) && (modrm =? 193) then
          Some (Plain (Cmp (Reg R9) (RM (Reg RAX))) 3)
        else if (first =? 72) && (second =? 199) then
          match readImmediate 4 imm with
          | None => None
          | Some value =>
            if modrm =? 192 then Some (Plain (Mov64 (Reg RAX) (Imm (signExtend32 value))) 7)
            else if modrm =? 194 then Some (Plain (Mov64 (Reg RDX) (Imm (signExtend32 value))) 7)
            else None
          end
        else None
      end
    end
  end.

Lemma image_length : List.length imageBytes = 140%nat.
Proof. reflexivity. Qed.
Lemma image_byte_bounds : forallb byteValid imageBytes = true.
Proof. vm_compute; reflexivity. Qed.
Lemma decode_start : decodeSmall (skipn 0 imageBytes) =
  Some (Plain (Mov64 (Reg RAX) (Imm driverNeed)) 10).
Proof. vm_compute; reflexivity. Qed.
Lemma decode_compare : decodeSmall (skipn 10 imageBytes) =
  Some (Plain (Cmp (Reg R9) (RM (Reg RAX))) 3).
Proof. vm_compute; reflexivity. Qed.
Lemma decode_branch : decodeSmall (skipn 13 imageBytes) = Some (RelativeBelow 110 2).
Proof. vm_compute; reflexivity. Qed.
Lemma decode_zero : decodeSmall (skipn 125 imageBytes) =
  Some (Plain (Mov64 (Reg RAX) (Imm 0)) 7).
Proof. vm_compute; reflexivity. Qed.
Lemma decode_one : decodeSmall (skipn 132 imageBytes) =
  Some (Plain (Mov64 (Reg RDX) (Imm 1)) 7).
Proof. vm_compute; reflexivity. Qed.
Lemma decode_return : decodeSmall (skipn 139 imageBytes) = Some (Plain Ret 1).
Proof. vm_compute; reflexivity. Qed.
Lemma decode_truncated_immediate : decodeSmall [72; 184; 1; 2] = None.
Proof. vm_compute; reflexivity. Qed.
Lemma decode_invalid_immediate_byte : decodeSmall [72; 199; 192; 256; 0; 0; 0] = None.
Proof. vm_compute; reflexivity. Qed.
Lemma decode_negative_displacement : decodeSmall [114; 255] = Some (RelativeBelow (-1) 2).
Proof. vm_compute; reflexivity. Qed.
Lemma decode_negative_immediate : decodeSmall [72; 199; 194; 255; 255; 255; 255] =
  Some (Plain (Mov64 (Reg RDX) (Imm (-1))) 7).
Proof. vm_compute; reflexivity. Qed.
Lemma decode_unsupported : decodeSmall [144] = None.
Proof. vm_compute; reflexivity. Qed.

(** These are ELF virtual addresses, not file offsets. For this PIE the
    operating system adds one load bias to every virtual code address. *)
Definition startVirtual : Z := 1675062.
Definition imagePC (loadBias : Z) (offset : nat) : word :=
  W (loadBias + startVirtual + Z.of_nat offset).
Definition ImageFits (loadBias : Z) : Prop :=
  0 <= loadBias /\ loadBias + startVirtual + 140 < wordModulus.
Definition imageLabels (loadBias : Z) (label : string) : word :=
  if String.eqb label "ca_start" then imagePC loadBias 0
  else if String.eqb label "ca_drv_decline" then imagePC loadBias 125
  else W 0.
Definition resolveDecoded loadBias (offset : nat) (d : decoded) : option (instruction * word) :=
  match d with
  | Plain i size => Some (i, imagePC loadBias (offset + size))
  | RelativeBelow displacement size =>
    let target := W (loadBias + startVirtual + Z.of_nat (offset + size) + displacement) in
    if eqb target (imagePC loadBias 125)
    then Some (JumpIf CB "ca_drv_decline", imagePC loadBias (offset + size))
    else None
  end.
Definition imageFetch loadBias (pc : word) : option (instruction * word) :=
  let offset := U pc - (loadBias + startVirtual) in
  if (0 <=? offset) && (offset <? 140) then
    match decodeSmall (skipn (Z.to_nat offset) imageBytes) with
    | Some d => resolveDecoded loadBias (Z.to_nat offset) d
    | None => None
    end
  else None.
Definition imageExecutable loadBias := Executable (imageLabels loadBias) (imageFetch loadBias).

Lemma image_pc_unsigned loadBias offset : ImageFits loadBias -> (offset <= 140)%nat ->
  U (imagePC loadBias offset) = loadBias + startVirtual + Z.of_nat offset.
Proof.
  intros [Lower Upper] Bound. unfold imagePC. rewrite U_W, Z.mod_small; [reflexivity|].
  unfold startVirtual in *; lia.
Qed.
Lemma fetch_at loadBias offset : ImageFits loadBias -> (offset < 140)%nat ->
  imageFetch loadBias (imagePC loadBias offset) =
  match decodeSmall (skipn offset imageBytes) with
  | Some d => resolveDecoded loadBias offset d | None => None end.
Proof.
  intros Fits Bound. unfold imageFetch.
  rewrite image_pc_unsigned by (try exact Fits; lia).
  replace (loadBias + startVirtual + Z.of_nat offset - (loadBias + startVirtual))
    with (Z.of_nat offset) by lia.
  rewrite Nat2Z.id.
  assert (Lower : (0 <=? Z.of_nat offset) = true) by (apply Z.leb_le; lia).
  assert (Upper : (Z.of_nat offset <? 140) = true) by (apply Z.ltb_lt; lia).
  now rewrite Lower, Upper.
Qed.
Lemma fetch_start loadBias : ImageFits loadBias ->
  fetch (imageExecutable loadBias) (imagePC loadBias 0) =
    Some (Mov64 (Reg RAX) (Imm driverNeed), imagePC loadBias 10).
Proof. intro Fits; cbn [imageExecutable fetch]; rewrite fetch_at, decode_start by (try exact Fits; lia); reflexivity. Qed.
Lemma fetch_compare loadBias : ImageFits loadBias ->
  fetch (imageExecutable loadBias) (imagePC loadBias 10) =
    Some (Cmp (Reg R9) (RM (Reg RAX)), imagePC loadBias 13).
Proof. intro Fits; cbn [imageExecutable fetch]; rewrite fetch_at, decode_compare by (try exact Fits; lia); reflexivity. Qed.
Lemma fetch_branch loadBias : ImageFits loadBias ->
  fetch (imageExecutable loadBias) (imagePC loadBias 13) =
    Some (JumpIf CB "ca_drv_decline", imagePC loadBias 15).
Proof.
  intro Fits; cbn [imageExecutable fetch]; rewrite fetch_at, decode_branch by (try exact Fits; lia).
  unfold resolveDecoded. change
    ((if eqb (W (loadBias + startVirtual + 15 + 110)) (W (loadBias + startVirtual + 125))
      then Some (JumpIf CB "ca_drv_decline", imagePC loadBias 15) else None) =
      Some (JumpIf CB "ca_drv_decline", imagePC loadBias 15)).
  replace (loadBias + startVirtual + 15 + 110) with (loadBias + startVirtual + 125) by lia.
  now rewrite eqb_refl.
Qed.
Lemma fetch_zero loadBias : ImageFits loadBias ->
  fetch (imageExecutable loadBias) (imagePC loadBias 125) =
    Some (Mov64 (Reg RAX) (Imm 0), imagePC loadBias 132).
Proof. intro Fits; cbn [imageExecutable fetch]; rewrite fetch_at, decode_zero by (try exact Fits; lia); reflexivity. Qed.
Lemma fetch_one loadBias : ImageFits loadBias ->
  fetch (imageExecutable loadBias) (imagePC loadBias 132) =
    Some (Mov64 (Reg RDX) (Imm 1), imagePC loadBias 139).
Proof. intro Fits; cbn [imageExecutable fetch]; rewrite fetch_at, decode_one by (try exact Fits; lia); reflexivity. Qed.
Lemma fetch_return loadBias : ImageFits loadBias ->
  fetch (imageExecutable loadBias) (imagePC loadBias 139) = Some (Ret, imagePC loadBias 140).
Proof. intro Fits; cbn [imageExecutable fetch]; rewrite fetch_at, decode_return by (try exact Fits; lia); reflexivity. Qed.

Theorem actual_image_declines_small_region loadBias d ra :
  ImageFits loadBias -> U (regs d R9) < driverNeed ->
  load 8 (dmem d) (regs d RSP) = Some ra ->
  Eventually (imageExecutable loadBias) (DeclineResult d ra)
    (State d (imagePC loadBias 0)).
Proof.
  intros Fits Small Return.
  eapply ev_movRI; [apply fetch_start; exact Fits|].
  eapply ev_cmpRR; [apply fetch_compare; exact Fits|].
  change (Eventually (imageExecutable loadBias) (DeclineResult d ra)
    (State (compared d) (imagePC loadBias 13))).
  eapply ev_branch; [apply fetch_branch; exact Fits|].
  cbn [machine]. rewrite compared_below by exact Small.
  change (Eventually (imageExecutable loadBias) (DeclineResult d ra)
    (State (compared d) (imagePC loadBias 125))).
  eapply ev_movRI; [apply fetch_zero; exact Fits|].
  eapply ev_movRI; [apply fetch_one; exact Fits|].
  eapply ev_ret; [apply fetch_return; exact Fits|exact Return|].
  apply Ev_done; apply returned_result.
Qed.
Print Assumptions actual_image_declines_small_region.
End X64DeclineBytes.
