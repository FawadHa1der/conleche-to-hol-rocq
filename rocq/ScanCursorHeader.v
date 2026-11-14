(** The metadata-value reader factored from Fast.scanLineLoop's kMeta arm.
    It preserves the original value cursor on every object error. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanFastHexSlice
  ScanFastEscapeBounds ScanCursorBraced ScanCursorBracedWord.
Import ListNotations ScanTypes ScanCursorResult.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanCursorHeader.
Definition scanHeader(b:Bytes)i : Result LinePayload :=
  if negb(ScanCursor.byteAt b i=?123)then Failure expectedObject i else
  let e:=ScanCursorBraced.skipBraced b(i+1)0 in
  if e=?0 then Failure expectedObject i else Success LPHeader e.
Definition scanHeaderWord width(b:Bytes)i : Result LinePayload :=
  if negb(ScanCursor.byteAt b i=?123)then Failure expectedObject i else
  let e:=ScanCursorBracedWord.skipBraced width b((i+1)mod width)0 in
  if e=?0 then Failure expectedObject i else Success LPHeader e.
Lemma header_step c rest : Scan.naiveHeader(c::rest)=
  if c=?123 then match Scan.naiveSkipBraced rest 0 with
    | Some last=>ok LPHeader last|None=>err expectedObject(c::rest)end
  else err expectedObject(c::rest).
Proof.
  do 123(destruct c as[|c];[reflexivity|]);destruct c as[|c];reflexivity.
Qed.
Theorem refines b i : erase b(scanHeader b i)=Scan.naiveHeader(skipn i b).
Proof.
  destruct(skipn i b)as[|c rest]eqn:Suffix.
  - assert(Head:ScanCursor.byteAt b i=0).
    {replace i with(i+0)at 1 by lia;rewrite ScanFastHexSlice.byteAt_suffix,Suffix;reflexivity. }
    unfold scanHeader;rewrite Head;cbn [Nat.eqb negb erase];rewrite Suffix;reflexivity.
  - destruct(ScanCursor.suffix_head b i c rest Suffix)as[Head Tail].
    rewrite header_step;unfold scanHeader;rewrite Head.
    destruct(c=?123);cbn [negb].
    + replace(i+1)with(S i)by lia;rewrite <-Tail,ScanCursorBraced.source;cbn zeta.
      destruct(ScanCursorBraced.skipBraced b(S i)0=?0);cbn [erase];try reflexivity;rewrite Suffix,Tail;reflexivity.
    + cbn [erase];rewrite Suffix;reflexivity.
Qed.
Theorem success_bounds b i value e : scanHeader b i=Success value e -> i<e<=List.length b.
Proof.
  unfold scanHeader;destruct(negb(ScanCursor.byteAt b i=?123));[discriminate|].
  destruct(ScanCursorBraced.skipBraced b(i+1)0=?0)eqn:E;[discriminate|].
  intro H;inversion H;subst;apply Nat.eqb_neq in E;pose proof(ScanCursorBraced.bounds b(i+1)0 E);lia.
Qed.
Theorem word_refines width b i : List.length b<width -> scanHeaderWord width b i=scanHeader b i.
Proof.
  intro Size;unfold scanHeaderWord,scanHeader.
  destruct(negb(ScanCursor.byteAt b i=?123))eqn:Q;[reflexivity|].
  apply negb_false_iff,Nat.eqb_eq in Q.
  assert(J:i<List.length b)by(apply ScanFastEscapeBounds.byte_nonzero;rewrite Q;discriminate).
  rewrite(Nat.mod_small(i+1)width)by lia;rewrite ScanCursorBracedWord.refines by exact Size;reflexivity.
Qed.
Theorem word_list_refines width b i : List.length b<width ->
  erase b(scanHeaderWord width b i)=Scan.naiveHeader(skipn i b).
Proof. intro Size;rewrite word_refines by exact Size;apply refines. Qed.
End ScanCursorHeader.
Print Assumptions ScanCursorHeader.refines.
Print Assumptions ScanCursorHeader.word_list_refines.
Print Assumptions ScanCursorHeader.success_bounds.
