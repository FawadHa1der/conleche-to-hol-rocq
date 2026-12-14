(** A successful scalar decoding uses at most the supplied bytes.
    Appending bytes cannot change the instruction or its width. This
    lets the image proof check a single instruction in isolation while
    the executable fetches a larger window. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith
  Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64DecodeRM X64DecodeAlu X64DecodeChecker.
Import ListNotations X64Words X64 X64DecodeRM X64DecodeAlu X64DecodeChecker.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DecodeCheckerPrefix.

(** Split only the integer pattern matches of the instruction decoder.
    A wildcard case leaves the unused opcode bits symbolic. *)
Local Ltac opcode_cases :=
  cbn beta iota zeta;
  repeat match goal with
    | |- context [match ?v with _ => _ end] =>
      is_var v; let T := type of v in
      first [constr_eq T Z | constr_eq T positive];
      destruct v; cbn beta iota zeta
  end.

Local Ltac same_result :=
  let Read := fresh "Read" in
  intro Read; split; [inversion Read; cbn [List.length]; lia | exact Read].

Lemma decodeMove_prefix rex opcode xs tail op n :
  decodeMove rex opcode xs = Some (op,n) ->
  (n <= List.length xs)%nat /\ decodeMove rex opcode (xs ++ tail) = Some (op,n).
Proof.
  unfold decodeMove.
  destruct (decodeRM rex xs) as [[[r d] m]|] eqn:RM; [|discriminate].
  destruct (decodeRM_prefix rex xs tail r d m RM) as [Bound Extend].
  rewrite Extend. opcode_cases.
  all: lazymatch goal with
  | |- context [Z.leb 72 ?prefix] => destruct (72 <=? prefix); same_result
  | |- context [signedLE _ _] => destruct r; try discriminate
  | |- context [match ?dest with _ => _ end] => destruct dest; [discriminate|same_result]
  | _ => discriminate
  end.
  exact (aluImmediate_prefix 4 m xs tail (Mov64 d) op n Bound).
Qed.

Lemma decodeWideEscape_prefix rex xs tail op n :
  decodeWideEscape rex xs = Some (op,n) ->
  (n <= List.length xs)%nat /\ decodeWideEscape rex (xs ++ tail) = Some (op,n).
Proof.
  destruct xs as [|b xs]; [discriminate|]. unfold decodeWideEscape. cbn [app].
  destruct (decodeRM rex xs) as [[[r d] m]|] eqn:RM; [|discriminate].
  destruct (decodeRM_prefix rex xs tail r d m RM) as [Bound Extend].
  rewrite Extend. generalize (UB b). intro opcode. opcode_cases.
  all: lazymatch goal with
  | |- context [decodeCondition ?cc] => destruct (decodeCondition cc); [same_result|discriminate]
  | |- context [match ?dest with _ => _ end] => destruct dest; [discriminate|same_result]
  | _ => same_result
  end.
Qed.

(** Common fallback for all wide opcodes other than the escape and
    move forms. *)
Local Definition wideOther rex opcode xs :=
  if (184 <=? opcode) && (opcode <=? 191) then
    match regOf (opcode - 184 + 8 * (rex mod 2)), signedLE 8 xs with
    | Some r,Some z => Some (Mov64 (Reg r) (Imm z),8%nat)
    | _,_ => None
    end
  else decodeALU rex opcode xs.

Local Lemma wideOther_prefix rex opcode xs tail op n :
  wideOther rex opcode xs = Some (op,n) ->
  (n <= List.length xs)%nat /\ wideOther rex opcode (xs ++ tail) = Some (op,n).
Proof.
  unfold wideOther. destruct ((184 <=? opcode) && (opcode <=? 191)).
  - destruct (regOf (opcode - 184 + 8 * (rex mod 2))); [|discriminate].
    destruct (signedLE 8 xs) as [z|] eqn:Imm; [|discriminate].
    destruct (signedLE_prefix 8 xs tail z Imm) as [Bound Extend].
    rewrite Extend. same_result.
  - exact (decodeALU_prefix rex opcode xs tail op n).
Qed.

Lemma decodeWide_prefix rex opcode xs tail op n :
  decodeWide rex opcode xs = Some (op,n) ->
  (n <= List.length xs)%nat /\ decodeWide rex opcode (xs ++ tail) = Some (op,n).
Proof.
  unfold decodeWide. opcode_cases.
  all: lazymatch goal with
  | |- context [decodeWideEscape _ _] => apply decodeWideEscape_prefix
  | |- context [decodeMove _ _ _] => apply decodeMove_prefix
  | |- context [decodeALU _ ?code _] => exact (wideOther_prefix rex code xs tail op n)
  end.
Qed.

Lemma decodeStack_zero rex opcode op n :
  decodeStack rex opcode = Some (op,n) -> n = 0%nat.
Proof.
  unfold decodeStack. destruct ((80 <=? opcode) && (opcode <=? 95)); [|discriminate].
  destruct (regOf (opcode mod 8 + 8 * (rex mod 2))); [|discriminate].
  intro Read. now inversion Read.
Qed.

Lemma decodePrefixed_prefix rex opcode xs tail op n :
  decodePrefixed rex opcode xs = Some (op,n) ->
  (n <= List.length xs)%nat /\ decodePrefixed rex opcode (xs ++ tail) = Some (op,n).
Proof.
  unfold decodePrefixed. destruct (72 <=? rex); [apply decodeWide_prefix|].
  opcode_cases.
  all: lazymatch goal with
  | |- context [decodeMove _ _ _] => apply decodeMove_prefix
  | |- context [decodeStack _ ?code] =>
      intro Read; split; [rewrite (decodeStack_zero rex code op n Read); lia|exact Read]
  end.
Qed.

Lemma widen_prefix rex opcode extra xs tail op n :
  widen extra (decodePrefixed rex opcode xs) = Some (op,n) ->
  (n <= extra + List.length xs)%nat /\
  widen extra (decodePrefixed rex opcode (xs ++ tail)) = Some (op,n).
Proof.
  destruct (decodePrefixed rex opcode xs) as [[i k]|] eqn:Decoded; [|discriminate].
  destruct (decodePrefixed_prefix rex opcode xs tail i k Decoded) as [Bound Extend].
  rewrite Extend. cbn [widen]. same_result.
Qed.

Lemma relative_prefix symbols name p mk extra k xs tail op n :
  relative symbols name p mk (extra+k) k xs = Some (op,n) ->
  (n <= extra + List.length xs)%nat /\
  relative symbols name p mk (extra+k) k (xs ++ tail) = Some (op,n).
Proof.
  unfold relative. destruct (signedLE k xs) as [z|] eqn:Imm; [|discriminate].
  destruct (signedLE_prefix k xs tail z Imm) as [Bound Extend]. rewrite Extend.
  destruct (eqb _ _); [same_result|discriminate].
Qed.

Lemma relativeCond_prefix symbols name p cc extra k xs tail op n :
  relativeCond symbols name p cc (extra+k) k xs = Some (op,n) ->
  (n <= extra + List.length xs)%nat /\
  relativeCond symbols name p cc (extra+k) k (xs ++ tail) = Some (op,n).
Proof.
  unfold relativeCond. destruct (decodeCondition cc); [apply relative_prefix|discriminate].
Qed.

Local Definition firstOther symbols name p opcode xs :=
  if (64 <=? opcode) && (opcode <? 80) then
    match xs with
    | c::rest => widen 2 (decodePrefixed opcode (UB c) rest)
    | [] => None
    end
  else if (112 <=? opcode) && (opcode <? 128)
  then relativeCond symbols name p (opcode - 112) 2 1 xs
  else widen 1 (decodePrefixed 0 opcode xs).

Local Lemma firstOther_prefix symbols name p opcode xs tail op n :
  firstOther symbols name p opcode xs = Some (op,n) ->
  (n <= 1 + List.length xs)%nat /\ firstOther symbols name p opcode (xs ++ tail) = Some (op,n).
Proof.
  unfold firstOther. destruct ((64 <=? opcode) && (opcode <? 80)).
  - destruct xs as [|b xs]; [discriminate|].
    exact (widen_prefix opcode (UB b) 2 xs tail op n).
  - destruct ((112 <=? opcode) && (opcode <? 128)).
    + exact (relativeCond_prefix symbols name p (opcode - 112) 1 1 xs tail op n).
    + exact (widen_prefix 0 opcode 1 xs tail op n).
Qed.

Theorem decodeAt_prefix symbols name p xs tail op n :
  decodeAt symbols name p xs = Some (op,n) ->
  (n <= List.length xs)%nat /\ decodeAt symbols name p (xs ++ tail) = Some (op,n).
Proof.
  destruct xs as [|b xs]; [discriminate|]. unfold decodeAt. cbn [app].
  generalize (UB b). intro opcode. opcode_cases.
  all: lazymatch goal with
  | |- context [Z.leb 64 ?code] =>
      exact (firstOther_prefix symbols name p code xs tail op n)
  | |- context [relative _ _ _ ?mk 5%nat 4%nat _] =>
      exact (relative_prefix symbols name p mk 1 4 xs tail op n)
  | |- context [relative _ _ _ ?mk 2%nat 1%nat _] =>
      exact (relative_prefix symbols name p mk 1 1 xs tail op n)
  | |- context [match ?input with _ => _ end] =>
      destruct input as [|c rest]; [discriminate|];
      exact (relativeCond_prefix symbols name p (UB c - 128) 2 4 rest tail op n)
  | |- context [Some (Ret,1%nat)] => same_result
  end.
Qed.

End X64DecodeCheckerPrefix.
Print Assumptions X64DecodeCheckerPrefix.decodeAt_prefix.
