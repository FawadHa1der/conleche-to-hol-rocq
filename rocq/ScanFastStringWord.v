(** Full 64-bit-capable indexed string scanning, including all modular
    additions, zero-default lookahead, failures and exact ending cursors. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult
  ScanCursorStringEnd ScanCursorStringWord ScanFastEscapeBounds ScanFastUnescape
  ScanFastUnescapeWord ScanFastString.
Import ListNotations ScanTypes ScanCursorResult.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanFastStringWord.
Definition scanString width (b:Bytes) i : Result Bytes :=
  if negb(ScanCursor.byteAt b i=?34)then Failure expectedString i else
  let j:=(i+1)mod width in let e:=ScanCursorStringWord.strClose width b j in
  if e=?0 then Failure expectedString i else
  let body:=firstn(e-j)(skipn j b)in
  if ScanCursorStringWord.hasEscape width b j e then
    match ScanFastUnescapeWord.decode width body with
    | Some s=>Success s((e+1)mod width)|None=>Failure badEscape i end
  else match ScanFastUnescape.finish body with
    | Some s=>Success s((e+1)mod width)|None=>Failure badUtf8 i end.
Theorem refines width b i : List.length b<width -> scanString width b i=ScanFastString.scanString b i.
Proof.
  intro size;unfold scanString,ScanFastString.scanString.
  destruct(negb(ScanCursor.byteAt b i=?34))eqn:Q;[reflexivity|].
  apply negb_false_iff,Nat.eqb_eq in Q.
  assert(inside:i<List.length b)by(apply ScanFastEscapeBounds.byte_nonzero;rewrite Q;discriminate).
  rewrite(Nat.mod_small(i+1)width)by lia.
  rewrite ScanCursorStringWord.strClose_refines by exact size.
  destruct(ScanCursorStringEnd.strClose b(i+1)=?0)eqn:E;[reflexivity|].
  apply Nat.eqb_neq in E;pose proof(ScanCursorStringEnd.strClose_bounds b(i+1)E)as[lo hi].
  rewrite ScanCursorStringWord.hasEscape_refines by exact size.
  assert(body_size:List.length(firstn(ScanCursorStringEnd.strClose b(i+1)-(i+1))(skipn(i+1)b))<width).
  { rewrite length_firstn,length_skipn;lia. }
  rewrite ScanFastUnescapeWord.refines by exact body_size.
  rewrite(Nat.mod_small(ScanCursorStringEnd.strClose b(i+1)+1)width)by lia;reflexivity.
Qed.
Theorem list_refines width b i : List.length b<width ->
  erase b(scanString width b i)=Scan.naiveStr(skipn i b).
Proof. intro size;rewrite refines by exact size;apply ScanFastString.refines. Qed.
Definition scanString64 b i:=scanString(Nat.pow 2 64)b i.
Theorem word64_refines b i : List.length b<Nat.pow 2 64 ->
  erase b(scanString64 b i)=Scan.naiveStr(skipn i b).
Proof. apply list_refines. Qed.
End ScanFastStringWord.
Print Assumptions ScanFastStringWord.refines.
Print Assumptions ScanFastStringWord.word64_refines.
