(** The full indexed string scanner preserves body slicing, escape versus
    raw UTF8 error categories, the input error cursor and successful suffix. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult
  ScanCursorStringEnd ScanCursorEscape ScanFastHexSlice ScanFastUnescape.
Import ListNotations ScanTypes ScanCursorResult.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanFastString.

Definition scanString (b:Bytes) (i:nat) : Result Bytes :=
  if negb(ScanCursor.byteAt b i=?34) then Failure expectedString i else
  let e:=ScanCursorStringEnd.strClose b (i+1) in
  if e=?0 then Failure expectedString i else
  let body:=firstn(e-(i+1))(skipn(i+1)b) in
  if ScanCursorEscape.hasEscape b (i+1) e then
    match ScanFastUnescape.decode body with
    | Some s => Success s (e+1)
    | None => Failure badEscape i
    end
  else match ScanFastUnescape.finish body with
    | Some s => Success s (e+1)
    | None => Failure badUtf8 i
    end.

Lemma nonquote c rest : c<>34 -> Scan.naiveStr(c::rest)=err expectedString(c::rest).
Proof.
  intro H; do 34 (destruct c as [|c]; [reflexivity|]).
  destruct c as [|c]; [contradiction|reflexivity].
Qed.

Theorem refines b i : erase b (scanString b i)=Scan.naiveStr(skipn i b).
Proof.
  destruct (skipn i b) as [|c rest] eqn:suffix.
  - assert (head:ScanCursor.byteAt b i=0).
    { replace i with (i+0) at 1 by lia; rewrite ScanFastHexSlice.byteAt_suffix,suffix; reflexivity. }
    unfold scanString; rewrite head; cbn [Nat.eqb negb erase]; rewrite suffix; reflexivity.
  - pose proof (ScanCursor.suffix_head b i c rest suffix) as [head tail].
    unfold scanString; rewrite head; destruct (c=?34) eqn:quote; cbn [negb].
    + apply Nat.eqb_eq in quote; rewrite quote in suffix |- *.
      replace (i+1) with (S i) by lia.
      pose proof (ScanCursorStringEnd.strClose_exact b (S i) ltac:(lia)) as body.
      rewrite tail in body. cbn [Scan.naiveStr]; rewrite body.
      remember (ScanCursorStringEnd.strClose b (S i)) as e; cbn zeta.
      destruct (e=?0); [cbn [erase];rewrite suffix;reflexivity|].
      rewrite ScanCursorEscape.hasEscape_slice,tail.
      destruct (existsb (Nat.eqb 92) (firstn(e-S i)rest)).
      * rewrite ScanFastUnescape.source.
        destruct (Scan.unescape (firstn(e-S i)rest)) as [output|]; [|cbn [erase];rewrite suffix;reflexivity].
        unfold ScanFastUnescape.finish.
        destruct (Scan.validUTF8 output); cbn [erase]; [replace(e+1)with(S e)by lia;reflexivity|rewrite suffix;reflexivity].
      * unfold ScanFastUnescape.finish.
        destruct (Scan.validUTF8 (firstn(e-S i)rest)); cbn [erase];
          [replace(e+1)with(S e)by lia;reflexivity|rewrite suffix;reflexivity].
    + apply Nat.eqb_neq in quote; rewrite nonquote by exact quote.
      cbn [erase]; rewrite suffix; reflexivity.
Qed.

Theorem error_position b i tag position : scanString b i=Failure tag position -> position=i.
Proof.
  unfold scanString; destruct (negb(ScanCursor.byteAt b i=?34)); [intro H;inversion H;reflexivity|].
  destruct (ScanCursorStringEnd.strClose b (i+1)=?0); [intro H;inversion H;reflexivity|].
  destruct (ScanCursorEscape.hasEscape b (i+1) (ScanCursorStringEnd.strClose b (i+1)));
    repeat match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x end;
    intro H; inversion H; reflexivity.
Qed.

Theorem success_bounds b i value next : scanString b i=Success value next ->
  i<next /\ next<=List.length b.
Proof.
  unfold scanString; destruct (negb(ScanCursor.byteAt b i=?34)); [discriminate|].
  destruct (ScanCursorStringEnd.strClose b (i+1)=?0) eqn:E; [discriminate|].
  apply Nat.eqb_neq in E; pose proof (ScanCursorStringEnd.strClose_bounds b (i+1) E) as [lo hi].
  destruct (ScanCursorEscape.hasEscape b (i+1) (ScanCursorStringEnd.strClose b (i+1)));
    repeat match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x end;
    intro H; inversion H; subst; split; lia.
Qed.
End ScanFastString.
Print Assumptions ScanFastString.refines.
Print Assumptions ScanFastString.error_position.
Print Assumptions ScanFastString.success_bounds.
