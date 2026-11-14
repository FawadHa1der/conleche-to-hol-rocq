(** Exact modular-USize forms of string termination and escape detection. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorStringEnd ScanCursorEscape.
Import ListNotations ScanTypes.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanCursorStringWord.
Fixpoint closeFuel (fuel width:nat) (b:Bytes) (j:nat) : nat :=
  match fuel with
  | 0 => 0
  | S fuel => if j<?length b then
    let c:=ScanCursor.byteAt b j in
    if c=?34 then j else if c=?92 then
      let j1:=(j+1) mod width in
      if j1<?length b then if ScanCursor.byteAt b j1<?32 then 0
        else closeFuel fuel width b ((j1+1)mod width)
      else 0
    else if c<?32 then 0 else closeFuel fuel width b ((j+1)mod width)
    else 0
  end.
Fixpoint hasFuel (fuel width:nat) (b:Bytes) (j e:nat) : bool :=
  match fuel with
  | 0 => false
  | S fuel => if j<?length b then if j<?e then
      if ScanCursor.byteAt b j=?92 then true else hasFuel fuel width b ((j+1)mod width) e
    else false else false
  end.
Definition strClose width b j := closeFuel (length b-j) width b j.
Definition hasEscape width b j e := hasFuel (length b-j) width b j e.

Lemma closeFuel_refines fuel width b j : length b<width ->
  closeFuel fuel width b j=ScanCursorStringEnd.closeFuel fuel b j.
Proof.
  revert j; induction fuel as [|fuel IH]; intros j size; [reflexivity|].
  cbn [closeFuel ScanCursorStringEnd.closeFuel].
  destruct (j<?length b) eqn:J; [|reflexivity]. apply Nat.ltb_lt in J.
  destruct (ScanCursor.byteAt b j=?34); [reflexivity|].
  assert (step:(j+1)mod width=S j) by (rewrite Nat.mod_small by lia;lia).
  destruct (ScanCursor.byteAt b j=?92).
  - rewrite step; destruct (S j<?length b) eqn:J1; [|reflexivity].
    apply Nat.ltb_lt in J1; destruct (ScanCursor.byteAt b(S j)<?32); [reflexivity|].
    rewrite Nat.mod_small by lia; replace(S j+1)with(S(S j))by lia;apply IH;exact size.
  - destruct (ScanCursor.byteAt b j<?32); [reflexivity|]. rewrite step;apply IH;exact size.
Qed.
Lemma hasFuel_refines fuel width b j e : length b<width ->
  hasFuel fuel width b j e=ScanCursorEscape.hasFuel fuel b j e.
Proof.
  revert j; induction fuel as [|fuel IH]; intros j size; [reflexivity|].
  cbn [hasFuel ScanCursorEscape.hasFuel].
  destruct (j<?length b) eqn:J; [|reflexivity]. apply Nat.ltb_lt in J.
  destruct(j<?e); [|reflexivity]. destruct(ScanCursor.byteAt b j=?92); [reflexivity|].
  rewrite Nat.mod_small by lia; replace(j+1)with(S j)by lia; apply IH;exact size.
Qed.
Theorem strClose_refines width b j : length b<width ->
  strClose width b j=ScanCursorStringEnd.strClose b j.
Proof. apply closeFuel_refines. Qed.
Theorem hasEscape_refines width b j e : length b<width ->
  hasEscape width b j e=ScanCursorEscape.hasEscape b j e.
Proof. apply hasFuel_refines. Qed.
End ScanCursorStringWord.
Print Assumptions ScanCursorStringWord.strClose_refines.
Print Assumptions ScanCursorStringWord.hasEscape_refines.
