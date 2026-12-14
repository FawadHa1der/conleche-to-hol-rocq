(** The direct branch target is determined by the current PC, instruction
    width and signed displacement. Source label spellings are unnecessary
    for runtime decoding, even when several labels share an address. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64Memory X64DecodeRM X64DecodeChecker
  X64DecodeRebase X64SizedImage X64LocalOpcodes.
Import ListNotations X64Words X64 X64Memory X64DecodeRM X64DecodeChecker
  X64DecodeRebase X64SizedImage X64LocalOpcodes.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64NumericDecode.

Definition displacementTarget (p : word) (width dispWidth : nat) (xs : list byte) :=
  match signedLE dispWidth xs with
  | Some z => add (offset p width) (W z)
  | None => W 0
  end.

(** Only transfer instructions use the result. The full decoder below
    still rejects unsupported conditions and missing displacement bytes. *)
Definition numericTarget (p : word) (bytes : list byte) : word :=
  match bytes with
  | [] => W 0
  | b :: xs =>
    match UB b with
    | 195 => W 0
    | 232 | 233 => displacementTarget p 5 4 xs
    | 235 => displacementTarget p 2 1 xs
    | 15 =>
      match xs with
      | _ :: tail => displacementTarget p 6 4 tail
      | [] => W 0
      end
    | opcode =>
      if (64 <=? opcode) && (opcode <? 80) then W 0
      else if (112 <=? opcode) && (opcode <? 128)
           then displacementTarget p 2 1 xs else W 0
    end
  end.

Definition numericDecode p bytes :=
  decodeAt (fun _ => numericTarget p bytes) EmptyString p bytes.

Definition erase (op : instruction) :=
  match op with
  | Jump _ => Jump EmptyString
  | JumpIf c _ => JumpIf c EmptyString
  | Call _ => Call EmptyString
  | _ => op
  end.

Lemma erase_local op : transfer op = false -> erase op = op.
Proof. destruct op; intro Plain; try discriminate; reflexivity. Qed.

Lemma numeric_local (symbols : string -> word) extra rex opcode xs op n :
  widen extra (decodePrefixed rex opcode xs) = Some (op,n) ->
  widen extra (decodePrefixed rex opcode xs) = Some (erase op,n) /\
  (transfer op = true -> symbols (targetName op) = W 0).
Proof.
  intro Decode.
  pose proof (local_widen extra rex opcode xs op n Decode) as Plain.
  rewrite (erase_local op Plain). split; [exact Decode|rewrite Plain; discriminate].
Qed.

Lemma numeric_relative symbols name p (mk : string -> instruction) width k xs op n :
  targetName (mk name) = name -> erase (mk name) = mk EmptyString ->
  relative symbols name p mk width k xs = Some (op,n) ->
  relative (fun _ => displacementTarget p width k xs) EmptyString p mk width k xs =
    Some (erase op,n) /\
  (transfer op = true -> symbols (targetName op) = displacementTarget p width k xs).
Proof.
  intros Named Erased Decode.
  destruct (relative_sound symbols name p mk width k xs (op,n) Decode)
    as (z & Read & Target & Result).
  injection Result as Op Width. subst op n.
  unfold relative, displacementTarget. rewrite Read. cbn beta iota zeta.
  rewrite eqb_refl, Erased, Named. split; [reflexivity|intro; symmetry; exact Target].
Qed.

Lemma numeric_condition symbols name p cc width k xs op n :
  relativeCond symbols name p cc width k xs = Some (op,n) ->
  relativeCond (fun _ => displacementTarget p width k xs) EmptyString p cc width k xs =
    Some (erase op,n) /\
  (transfer op = true -> symbols (targetName op) = displacementTarget p width k xs).
Proof.
  unfold relativeCond. destruct (decodeCondition cc) as [c|]; [|discriminate].
  exact (numeric_relative symbols name p (JumpIf c) width k xs op n eq_refl eq_refl).
Qed.

(** Split the first byte in the same way as decode_rebase. Neither the
    ModR/M decoder nor the memory model is unfolded here. *)
Local Ltac opcode_cases :=
  cbn beta iota zeta;
  repeat match goal with
    | |- context [match ?v with _ => _ end] =>
      is_var v; let T := type of v in
      first [constr_eq T Z | constr_eq T positive];
      destruct v; cbn beta iota zeta
  end.

Theorem numeric_decoding symbols name p bytes op n :
  decodeAt symbols name p bytes = Some (op,n) ->
  numericDecode p bytes = Some (erase op,n) /\
  (X64DecodeRebase.transfer op = true ->
    symbols (X64SizedImage.targetName op) = numericTarget p bytes).
Proof.
  destruct bytes as [|byte0 xs]; [discriminate|].
  unfold numericDecode, numericTarget, decodeAt.
  generalize (UB byte0). intro opcode. opcode_cases.
  all: lazymatch goal with
  | |- context [Z.leb 64 ?code] =>
      destruct ((64 <=? code) && (code <? 80));
        [destruct xs as [|c tail]; [discriminate|exact (numeric_local symbols 2 code (UB c) tail op n)]
        |destruct ((112 <=? code) && (code <? 128));
          [exact (numeric_condition symbols name p (code - 112) 2 1 xs op n)
          |exact (numeric_local symbols 1 0 code xs op n)]]
  | |- context [relative _ _ _ ?mk ?width ?k _] =>
      exact (numeric_relative symbols name p mk width k xs op n eq_refl eq_refl)
  | |- context [Some (Ret,1%nat)] =>
      intro Decode; injection Decode as Op Width; subst op n; split; [reflexivity|discriminate]
  | |- context [match ?input with _ => _ end] =>
      destruct input as [|c rest]; [discriminate|];
      exact (numeric_condition symbols name p (UB c - 128) 6 4 rest op n)
  end.
Qed.

End X64NumericDecode.
Print Assumptions X64NumericDecode.numeric_decoding.
