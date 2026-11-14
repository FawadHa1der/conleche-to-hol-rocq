(** Fuel-independent equations for the pinned source closing-quote
    scanner, used to justify the actual optimized plain-run skipping. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursor ScanCursorStringEnd.
Import ScanTypes.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceCloseEquation.
Lemma close_fuel_same fuel other b j : length b-j<=fuel -> length b-j<=other ->
  ScanCursorStringEnd.closeFuel fuel b j=ScanCursorStringEnd.closeFuel other b j.
Proof.
  revert other j;induction fuel as[|fuel IH];intros other j Enough Other.
  - destruct other;[reflexivity|cbn[ScanCursorStringEnd.closeFuel];rewrite(proj2(Nat.ltb_ge j(length b))ltac:(lia));reflexivity].
  - destruct other as[|other].
    + cbn[ScanCursorStringEnd.closeFuel];rewrite(proj2(Nat.ltb_ge j(length b))ltac:(lia));reflexivity.
    + cbn[ScanCursorStringEnd.closeFuel];destruct(j<?length b)eqn:Before;[apply Nat.ltb_lt in Before|reflexivity].
      destruct(ScanCursor.byteAt b j=?34);[reflexivity|].
      destruct(ScanCursor.byteAt b j=?92).
      * destruct(S j<?length b)eqn:Next;[apply Nat.ltb_lt in Next|reflexivity].
        destruct(ScanCursor.byteAt b(S j)<?32);[reflexivity|apply IH;lia].
      * destruct(ScanCursor.byteAt b j<?32);[reflexivity|apply IH;lia].
Qed.
Lemma close_fuel_enough fuel b j : length b-j<=fuel ->
  ScanCursorStringEnd.closeFuel fuel b j=ScanCursorStringEnd.strClose b j.
Proof. intro Enough;apply close_fuel_same;lia. Qed.
Theorem source_close_equation b j : ScanCursorStringEnd.strClose b j=
  if j<?length b then
    if ScanCursor.byteAt b j=?34 then j else
    if ScanCursor.byteAt b j=?92 then
      if S j<?length b then if ScanCursor.byteAt b(S j)<?32 then 0
        else ScanCursorStringEnd.strClose b(S(S j))else 0
    else if ScanCursor.byteAt b j<?32 then 0 else ScanCursorStringEnd.strClose b(S j)
  else 0.
Proof.
  unfold ScanCursorStringEnd.strClose at 1;destruct(j<?length b)eqn:Before.
  - apply Nat.ltb_lt in Before;replace(length b-j)with(S(length b-S j))by lia.
    cbn[ScanCursorStringEnd.closeFuel];rewrite(proj2(Nat.ltb_lt _ _)Before).
    destruct(ScanCursor.byteAt b j=?34);[reflexivity|].
    destruct(ScanCursor.byteAt b j=?92).
    + destruct(S j<?length b)eqn:Next;[apply Nat.ltb_lt in Next|reflexivity].
      destruct(ScanCursor.byteAt b(S j)<?32);[reflexivity|apply close_fuel_enough;lia].
    + destruct(ScanCursor.byteAt b j<?32);[reflexivity|apply close_fuel_enough;lia].
  - apply Nat.ltb_ge in Before;replace(length b-j)with 0 by lia;reflexivity.
Qed.
Print Assumptions source_close_equation.
End AguaLFrontSourceCloseEquation.
