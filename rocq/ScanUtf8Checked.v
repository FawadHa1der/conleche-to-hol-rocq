(** Checked scalar assembly and verification from the pinned Lean library.
    Char proof fields erase; the returned value remains the exact UInt32. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import ScanUtf8ByteClass ScanUtf8Assembly.
Open Scope Z_scope.
Unset Implicit Arguments.
Module ScanUtf8Checked.
Definition assemble2 w x : option Z :=
  if ScanUtf8ByteClass.invalidContinuation x then None else
  let r:=ScanUtf8Assembly.assemble2 w x in
  if r <? 128 then None else Some r.
Definition assemble3 w x y : option Z :=
  if ScanUtf8ByteClass.invalidContinuation x || ScanUtf8ByteClass.invalidContinuation y
  then None else
  let r:=ScanUtf8Assembly.assemble3 w x y in
  if r <? 2048 then None else
  if (55296 <=? r) && (r <=? 57343) then None else Some r.
Definition assemble4 w x y z : option Z :=
  if ScanUtf8ByteClass.invalidContinuation x || ScanUtf8ByteClass.invalidContinuation y ||
     ScanUtf8ByteClass.invalidContinuation z then None else
  let r:=ScanUtf8Assembly.assemble4 w x y z in
  if r <? 65536 then None else if 1114111 <? r then None else Some r.
Definition verify2 w x : bool :=
  if ScanUtf8ByteClass.invalidContinuation x then false else
  128 <=? ScanUtf8Assembly.assemble2 w x.
Definition verify3 w x y : bool :=
  if ScanUtf8ByteClass.invalidContinuation x || ScanUtf8ByteClass.invalidContinuation y
  then false else
  let r:=ScanUtf8Assembly.assemble3 w x y in
  (2048 <=? r) && ((r <? 55296) || (57343 <? r)).
Definition verify4 w x y z : bool :=
  if ScanUtf8ByteClass.invalidContinuation x || ScanUtf8ByteClass.invalidContinuation y ||
     ScanUtf8ByteClass.invalidContinuation z then false else
  let r:=ScanUtf8Assembly.assemble4 w x y z in
  (65536 <=? r) && (r <=? 1114111).
Definition isSome {A} (r:option A) := match r with Some _=>true|None=>false end.

Ltac bool_cases :=
  repeat match goal with
  | |- context[Z.ltb ?a ?b] => destruct (Z.ltb a b) eqn:?
  | |- context[Z.leb ?a ?b] => destruct (Z.leb a b) eqn:?
  end;
  repeat match goal with
  | H:Z.ltb _ _=true |- _ => apply Z.ltb_lt in H
  | H:Z.ltb _ _=false |- _ => apply Z.ltb_ge in H
  | H:Z.leb _ _=true |- _ => apply Z.leb_le in H
  | H:Z.leb _ _=false |- _ => apply Z.leb_gt in H
  end;cbn;try reflexivity;lia.
Theorem verify2_isSome w x : verify2 w x=isSome(assemble2 w x).
Proof.
  unfold verify2,assemble2;destruct(ScanUtf8ByteClass.invalidContinuation x);
    cbn [isSome];try reflexivity;bool_cases.
Qed.
Theorem verify3_isSome w x y : verify3 w x y=isSome(assemble3 w x y).
Proof.
  unfold verify3,assemble3;
    destruct(ScanUtf8ByteClass.invalidContinuation x || ScanUtf8ByteClass.invalidContinuation y);
    cbn [isSome];try reflexivity;bool_cases.
Qed.
Theorem verify4_isSome w x y z : verify4 w x y z=isSome(assemble4 w x y z).
Proof.
  unfold verify4,assemble4;
    destruct(ScanUtf8ByteClass.invalidContinuation x || ScanUtf8ByteClass.invalidContinuation y ||
      ScanUtf8ByteClass.invalidContinuation z);
    cbn [isSome];try reflexivity;bool_cases.
Qed.
End ScanUtf8Checked.
Print Assumptions ScanUtf8Checked.verify2_isSome.
Print Assumptions ScanUtf8Checked.verify3_isSome.
Print Assumptions ScanUtf8Checked.verify4_isSome.
