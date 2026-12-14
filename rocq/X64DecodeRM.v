(** ModR/M decoding for scalar x86-64 operands in the checker. Input
    begins immediately after the opcode. The caller supplies the full
    REX byte (or zero for no prefix) and chooses the operand size.
    The address type requires a base register, so RIP-relative operands
    and SIB without a base have no decoding here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64.
Import ListNotations X64Words X64.
Open Scope list_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DecodeRM.

(** The encoding order differs from the constructor order of [reg]. *)
Definition regOf (n : Z) : option reg :=
  if (0 <=? n) && (n <? 16) then
    nth_error [RAX;RCX;RDX;RBX;RSP;RBP;RSI;RDI;R8;R9;R10;R11;R12;R13;R14;R15]
      (Z.to_nat n)
  else None.

Fixpoint unsignedLE (width : nat) (xs : list byte) : option Z :=
  match width with
  | O => Some 0
  | Datatypes.S k =>
      match xs with
      | [] => None
      | b :: tail => option_map (fun v => UB b + 256 * v) (unsignedLE k tail)
      end
  end.

Definition signedLE (width : nat) (xs : list byte) : option Z :=
  if Nat.eqb width 1 || Nat.eqb width 4 || Nat.eqb width 8 then
    let size := 2 ^ (8 * Z.of_nat width) in
    option_map (fun v => if v <? size / 2 then v else v - size) (unsignedLE width xs)
  else None.

Definition rexField (rex bit field : Z) :=
  if Z.testbit rex bit then field + 8 else field.
Definition middleField (v : Z) := (v / 8) mod 8.
Definition sibScale (sib : Z) :=
  let bits := sib / 64 in
  if bits =? 0 then Sc1 else if bits =? 1 then Sc2 else if bits =? 2 then Sc4 else Sc8.

(** The index escape checks the extended number: 4 omits an index,
    while 12 denotes R12. The mode-zero base escape checks the low
    three bits, irrespective of the B extension. *)
Definition decodeBase (rex mode low : Z) : option reg :=
  if (mode =? 0) && (low =? 5) then None else regOf (rexField rex 0 low).

Definition decodeSIB (rex mode : Z) (b : byte) : option (reg * option (reg * scale)) :=
  let sib := UB b in
  let ix := rexField rex 1 (middleField sib) in
  match decodeBase rex mode (sib mod 8) with
  | None => None
  | Some baseReg =>
      if ix =? 4 then Some (baseReg, None)
      else option_map (fun r => (baseReg, Some (r, sibScale sib))) (regOf ix)
  end.

Definition decodeDisp (mode : Z) (r baseReg : reg) (ix : option (reg * scale))
    (used : nat) (xs : list byte) : option (reg * rm * nat) :=
  if mode =? 0 then Some (r, Mem (Addr baseReg ix 0), used)
  else
    let width := if mode =? 1 then 1%nat else 4%nat in
    option_map (fun dx => (r, Mem (Addr baseReg ix dx), (used + width)%nat))
      (signedLE width xs).

Definition decodeRM (rex : Z) (xs : list byte) : option (reg * rm * nat) :=
  if (rex =? 0) || ((64 <=? rex) && (rex <? 80)) then
    match xs with
    | [] => None
    | b :: rest =>
        let mode := UB b / 64 in
        let low := UB b mod 8 in
        match regOf (rexField rex 2 (middleField (UB b))) with
        | None => None
        | Some r =>
            if mode =? 3 then
              option_map (fun q => (r, Reg q, 1%nat)) (regOf (rexField rex 0 low))
            else if low =? 4 then
              match rest with
              | [] => None
              | sib :: tail =>
                  match decodeSIB rex mode sib with
                  | Some (baseReg, ix) => decodeDisp mode r baseReg ix 2 tail
                  | None => None
                  end
              end
            else
              match decodeBase rex mode low with
              | Some baseReg => decodeDisp mode r baseReg None 1 rest
              | None => None
              end
        end
    end
  else None.

(** Successful prefix reads never inspect a following operand or
    instruction. The bounds also rule out accepting a truncated field. *)
Lemma unsignedLE_prefix width xs tail z :
  unsignedLE width xs = Some z ->
  (width <= List.length xs)%nat /\ unsignedLE width (xs ++ tail) = Some z.
Proof.
  revert xs z. induction width as [|k IH]; intros xs z Read.
  - split; [lia|exact Read].
  - destruct xs as [|b xs]; [discriminate|].
    cbn [unsignedLE] in Read. destruct (unsignedLE k xs) as [v|] eqn:Head; [|discriminate].
    destruct (IH xs v Head) as [Bound Extend].
    split; [cbn [List.length]; lia|]. cbn [app unsignedLE]. now rewrite Extend.
Qed.

Lemma signedLE_prefix width xs tail z :
  signedLE width xs = Some z ->
  (width <= List.length xs)%nat /\ signedLE width (xs ++ tail) = Some z.
Proof.
  unfold signedLE.
  destruct (Nat.eqb width 1 || Nat.eqb width 4 || Nat.eqb width 8); [|discriminate].
  destruct (unsignedLE width xs) as [v|] eqn:Head; [|discriminate].
  destruct (unsignedLE_prefix width xs tail v Head) as [Bound Extend].
  rewrite Extend. intro Read. exact (conj Bound Read).
Qed.

Lemma decodeDisp_prefix mode r baseReg ix used xs tail dst op n :
  decodeDisp mode r baseReg ix used xs = Some (dst, op, n) ->
  (n <= used + List.length xs)%nat /\
  decodeDisp mode r baseReg ix used (xs ++ tail) = Some (dst, op, n).
Proof.
  unfold decodeDisp. destruct (mode =? 0).
  - intro Read. split; [inversion Read; lia|exact Read].
  - cbn zeta. set (width := if mode =? 1 then 1%nat else 4%nat).
    destruct (signedLE width xs) as [v|] eqn:Head; [|discriminate].
    destruct (signedLE_prefix width xs tail v Head) as [Bound Extend].
    rewrite Extend. intro Read. split; [inversion Read; lia|exact Read].
Qed.

Theorem decodeRM_prefix rex xs tail r op n :
  decodeRM rex xs = Some (r, op, n) ->
  (n <= List.length xs)%nat /\ decodeRM rex (xs ++ tail) = Some (r, op, n).
Proof.
  unfold decodeRM.
  destruct ((rex =? 0) || ((64 <=? rex) && (rex <? 80))); [|discriminate].
  destruct xs as [|b rest]; [discriminate|]. cbn [app].
  destruct (regOf (rexField rex 2 (middleField (UB b)))) as [dst|]; [|discriminate].
  destruct (UB b / 64 =? 3).
  - destruct (regOf (rexField rex 0 (UB b mod 8))); [|discriminate].
    intro Read. split; [inversion Read; cbn [List.length]; lia|exact Read].
  - destruct (UB b mod 8 =? 4).
    + destruct rest as [|sib xs]; [discriminate|]. cbn [app].
      destruct (decodeSIB rex (UB b / 64) sib) as [[baseReg ix]|]; [|discriminate].
      exact (decodeDisp_prefix (UB b / 64) dst baseReg ix 2 xs tail r op n).
    + destruct (decodeBase rex (UB b / 64) (UB b mod 8)) as [baseReg|]; [|discriminate].
      exact (decodeDisp_prefix (UB b / 64) dst baseReg None 1 rest tail r op n).
Qed.

(** Register operand and two actual scaled loads in ca_f_nanon_find.
    The suffix can start with the next instruction. *)
Lemma rm_extended_register tail :
  decodeRM 77 (B 212 :: tail) = Some (R10, Reg R12, 1%nat).
Proof. vm_compute; reflexivity. Qed.

Lemma rm_header_load tail :
  decodeRM 77 (map B [148;247;40;2;0;0] ++ tail) =
    Some (R10, Mem (Addr R15 (Some (RSI, Sc8)) 552), 6%nat).
Proof. vm_compute; reflexivity. Qed.

Lemma rm_probe_load tail :
  decodeRM 74 (map B [28;219] ++ tail) =
    Some (RBX, Mem (Addr RBX (Some (R11, Sc8)) 0), 2%nat).
Proof. vm_compute; reflexivity. Qed.

Lemma rm_sib_escapes tail :
  decodeRM 0 (map B [4;36] ++ tail) = Some (RAX, Mem (Addr RSP None 0), 2%nat) /\
  decodeRM 79 (map B [76;165;128] ++ tail) =
    Some (R9, Mem (Addr R13 (Some (R12, Sc4)) (-128)), 3%nat) /\
  decodeRM 72 (map B [133;192;255;255;255] ++ tail) =
    Some (RAX, Mem (Addr RBP None (-64)), 5%nat).
Proof. vm_compute; repeat split; reflexivity. Qed.

Lemma signedLE_hash_factor tail :
  signedLE 8 (map B [21;124;74;127;185;121;55;158] ++ tail) = Some (-7046029254386353131) /\
  unsignedLE 8 (map B [21;124;74;127;185;121;55;158] ++ tail) = Some 11400714819323198485.
Proof. vm_compute; split; reflexivity. Qed.

Lemma rm_reject_truncated :
  decodeRM 72 [] = None /\ decodeRM 72 [B 4] = None /\
  decodeRM 72 [B 64] = None /\
  decodeRM 77 (map B [148;247;40;2;0]) = None /\
  signedLE 8 (map B [21;124;74;127;185;121;55]) = None.
Proof. vm_compute; repeat split; reflexivity. Qed.

Lemma rm_reject_unsupported tail :
  decodeRM 73 (map B [5;0;0;0;0] ++ tail) = None /\
  decodeRM 73 (map B [4;37;0;0;0;0] ++ tail) = None /\
  decodeRM 80 (B 192 :: tail) = None /\ regOf (-1) = None /\ regOf 16 = None.
Proof. vm_compute; repeat split; reflexivity. Qed.

End X64DecodeRM.
Print Assumptions X64DecodeRM.decodeRM_prefix.
Print Assumptions X64DecodeRM.rm_header_load.
Print Assumptions X64DecodeRM.rm_probe_load.
