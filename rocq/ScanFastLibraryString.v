(** Complete modular string scanner with explicit pinned pure UTF8 library
    decoding, validation, character conversion and encoding implementations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorStringWord
  ScanFastStringWord ScanFastLibraryWord ScanFastLibraryUnescape ScanUtf8List.
Import ListNotations ScanTypes ScanCursorResult.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanFastLibraryString.
Definition scanString width(b:Bytes)i : Result Bytes :=
  if negb(ScanCursor.byteAt b i=?34)then Failure expectedString i else
  let j:=(i+1)mod width in let e:=ScanCursorStringWord.strClose width b j in
  if e=?0 then Failure expectedString i else
  let body:=firstn(e-j)(skipn j b)in
  if ScanCursorStringWord.hasEscape width b j e then
    match ScanFastLibraryWord.decode width body with
    | Some s=>Success s((e+1)mod width)|None=>Failure badEscape i end
  else match ScanFastLibraryUnescape.finish body with
    | Some s=>Success s((e+1)mod width)|None=>Failure badUtf8 i end.
Lemma bytes_firstn n b : Forall(fun c=>c<256)b -> Forall(fun c=>c<256)(firstn n b).
Proof.
  revert b;induction n as[|n IH];intros b B;[constructor|].
  destruct b as[|c b];[constructor|];inversion B;constructor;[assumption|apply IH;assumption].
Qed.
Theorem refines width b i : List.length b<width -> Forall(fun c=>c<256)b ->
  scanString width b i=ScanFastStringWord.scanString width b i.
Proof.
  intros Size Bytes;unfold scanString,ScanFastStringWord.scanString.
  destruct(negb(ScanCursor.byteAt b i=?34));[reflexivity|];cbn zeta.
  destruct(ScanCursorStringWord.strClose width b((i+1)mod width)=?0);[reflexivity|];cbn zeta.
  rewrite ScanFastLibraryWord.pure_refines.
  - rewrite ScanFastLibraryUnescape.finish_refines;[reflexivity|].
    apply bytes_firstn,ScanUtf8List.bytes_skipn;exact Bytes.
  - rewrite length_firstn,length_skipn;lia.
  - apply bytes_firstn,ScanUtf8List.bytes_skipn;exact Bytes.
Qed.
Theorem list_refines width b i : List.length b<width -> Forall(fun c=>c<256)b ->
  erase b(scanString width b i)=Scan.naiveStr(skipn i b).
Proof. intros Size Bytes;rewrite refines by assumption;apply ScanFastStringWord.list_refines;exact Size. Qed.
Definition scanString64 b i:=scanString(Nat.pow 2 64)b i.
Theorem word64_refines b i : List.length b<Nat.pow 2 64 -> Forall(fun c=>c<256)b ->
  erase b(scanString64 b i)=Scan.naiveStr(skipn i b).
Proof. apply list_refines. Qed.
End ScanFastLibraryString.
Print Assumptions ScanFastLibraryString.word64_refines.
