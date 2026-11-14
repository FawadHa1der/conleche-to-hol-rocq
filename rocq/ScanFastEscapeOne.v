(** Direct indexed single-escape operations from Frontend/Scan/Fast.lean.
    Cursor arithmetic here is the natural-number view; the decoder's
    monotonicity guards and modular cursor implementation are separate. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanFastHexWord ScanFastSurrogateWord.
Import ListNotations ScanTypes.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanFastEscapeOne.

Definition simple (d:nat) : option Z :=
  if d=?34 then Some 34%Z else if d=?92 then Some 92%Z
  else if d=?47 then Some 47%Z else if d=?98 then Some 8%Z
  else if d=?102 then Some 12%Z else if d=?110 then Some 10%Z
  else if d=?114 then Some 13%Z else if d=?116 then Some 9%Z else None.

Definition continuation (b:Bytes) (j:nat) (v:Z) : Z*nat :=
  let cont := (ScanCursor.byteAt b j =? 92) &&
      (ScanCursor.byteAt b (j+1) =?117) &&
      ((ScanCursor.byteAt b (j+1+1) =?100) || (ScanCursor.byteAt b (j+1+1) =?68)) in
  match (if cont then ScanFastHexWord.hex3 b (j+1+1+1) else None) with
  | Some w => if (w <? 3072)%Z then (65533%Z,j)
      else (ScanFastSurrogateWord.code v w,j+1+1+1+1+1+1)
  | None => (65533%Z,j)
  end.

Definition escape (b:Bytes) (j:nat) : option (Z*nat) :=
  let d:=ScanCursor.byteAt b (j+1) in
  match simple d with
  | Some cp => Some (cp,j+1+1)
  | None => if negb(d=?117) then None else
      match ScanFastHexWord.hex4 b (j+1+1) with
      | None => None
      | Some v =>
        let j6:=j+1+1+1+1+1+1 in
        if ((v <? 55296) || (57344 <=? v))%Z then Some(v,j6)
        else if (56320 <=? v)%Z then Some(65533%Z,j6)
        else Some(continuation b j6 v)
      end
  end.

Lemma simple_refines d : simple d = option_map Z.of_nat (Scan.simpleEscape d).
Proof.
  do 117 (destruct d as [|d]; [reflexivity|]); reflexivity.
Qed.

Lemma nat_le_z a b : (a <=? b) = (Z.of_nat a <=? Z.of_nat b)%Z.
Proof.
  destruct (a<=?b) eqn:N; destruct (Z.of_nat a <=? Z.of_nat b)%Z eqn:Z;
    try reflexivity; apply Nat.leb_le in N || apply Nat.leb_gt in N;
    apply Z.leb_le in Z || apply Z.leb_gt in Z; lia.
Qed.
Lemma nat_lt_z a b : (a <? b) = (Z.of_nat a <? Z.of_nat b)%Z.
Proof.
  destruct (a<?b) eqn:N; destruct (Z.of_nat a <? Z.of_nat b)%Z eqn:Z;
    try reflexivity; apply Nat.ltb_lt in N || apply Nat.ltb_ge in N;
    apply Z.ltb_lt in Z || apply Z.ltb_ge in Z; lia.
Qed.

Lemma surrogate_code_nat v w : ScanFastSurrogateWord.code (Z.of_nat v) (Z.of_nat w) =
  Z.of_nat ((v mod 1024)*1024+(w mod 1024)+65536).
Proof.
  rewrite ScanFastSurrogateWord.code_exact.
  rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,!Nat2Z.inj_mod; reflexivity.
Qed.

End ScanFastEscapeOne.
Print Assumptions ScanFastEscapeOne.simple_refines.
Print Assumptions ScanFastEscapeOne.surrogate_code_nat.
