(** Pinned String.Slice position iteration: compare with the end position,
    read the decoded character, and advance by the first byte's UTF8 width.
    The default character merely erases the source get's proof argument;
    valid input proves that branch unreachable. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Scan ScanCursor ScanUtf8List ScanUtf8Cursor ScanUtf8Size.
Import ListNotations.
Unset Implicit Arguments.
Module StringCursorFold.
Definition get b i:=match ScanUtf8Cursor.charAt b i with Some c=>c|None=>0 end.
Definition next b i:=i+ScanUtf8Size.byteSize(ScanCursor.byteAt b i).
Fixpoint foldFuel {A:Type}(f:A->nat->A) fuel b i (acc:A):option A:=
  match fuel with
  |0=>None
  |S fuel=>if i=?List.length b then Some acc else
    foldFuel f fuel b(next b i)(f acc(get b i))end.
Definition fold {A:Type}(f:A->nat->A)b acc:=foldFuel f(S(List.length b))b 0 acc.

Theorem foldFuel_decoded {A:Type}(f:A->nat->A) fuel b i acc cs:
  Forall(fun c=>c<256)b -> i<=List.length b -> List.length b-i<fuel ->
  Scan.decodeUTF8(skipn i b)=Some cs ->
  foldFuel f fuel b i acc=Some(fold_left f cs acc).
Proof.
  revert b i acc cs;induction fuel as[|fuel IH];intros b i acc cs Bytes Bound Fuel Dec;[lia|].
  cbn[foldFuel];destruct(i=?List.length b)eqn:AtEnd.
  - apply Nat.eqb_eq in AtEnd;rewrite ScanCursor.suffix_end in Dec by lia.
    cbn[Scan.decodeUTF8]in Dec;inversion Dec;reflexivity.
  - apply Nat.eqb_neq in AtEnd;assert(Inside:i<List.length b)by lia.
    pose proof(ScanCursor.suffix_cons b i Inside)as Suffix.
    pose proof(ScanUtf8List.bytes_skipn i b Bytes)as TailBytes.
    rewrite Suffix in TailBytes;inversion TailBytes as[|? ? Head Tail];subst.
    rewrite Suffix,ScanUtf8List.scan_step in Dec by exact TailBytes.
    unfold ScanUtf8List.resume in Dec.
    destruct(ScanUtf8List.step(ScanCursor.byteAt b i::skipn(S i)b))as[[cp n]|]eqn:Step;[|discriminate].
    destruct(Scan.decodeUTF8(skipn n(ScanCursor.byteAt b i::skipn(S i)b)))as[rest|]eqn:Rest;
      cbn[option_map]in Dec;[|discriminate].
    inversion Dec;subst cs;cbn[fold_left].
    destruct(ScanUtf8Size.step_size _ _ _ _ Head Step)as[Char Width].
    assert(Get:get b i=cp).
    {unfold get;rewrite ScanUtf8Cursor.charAt_list,Suffix,Step;reflexivity. }
    assert(Next:next b i=i+n)by(unfold next;rewrite Width;reflexivity).
    rewrite Get,Next;apply IH;try assumption.
    + pose proof(ScanUtf8List.step_progress _ _ _ Step)as Progress.
      rewrite <-Suffix,length_skipn in Progress;lia.
    + pose proof(ScanUtf8List.step_progress _ _ _ Step);lia.
    + rewrite <-Suffix,skipn_skipn in Rest.
      replace(n+i)with(i+n)in Rest by lia;exact Rest.
Qed.
Theorem decoded {A:Type}(f:A->nat->A)b acc cs:
  Forall(fun c=>c<256)b -> Scan.decodeUTF8 b=Some cs ->
  fold f b acc=Some(fold_left f cs acc).
Proof.
  intros Bytes Dec;apply foldFuel_decoded;try assumption;cbn;lia.
Qed.
Theorem get_present b i cs:
  Forall(fun c=>c<256)b -> i<List.length b ->
  Scan.decodeUTF8(skipn i b)=Some cs -> exists c,ScanUtf8Cursor.charAt b i=Some c.
Proof.
  intros Bytes Inside Dec;pose proof(ScanCursor.suffix_cons b i Inside)as Suffix.
  pose proof(ScanUtf8List.bytes_skipn i b Bytes)as TailBytes;rewrite Suffix in TailBytes.
  rewrite Suffix,ScanUtf8List.scan_step in Dec by exact TailBytes.
  unfold ScanUtf8List.resume in Dec;rewrite ScanUtf8Cursor.charAt_list,Suffix.
  destruct(ScanUtf8List.step(ScanCursor.byteAt b i::skipn(S i)b))as[[c n]|];[exists c;reflexivity|discriminate].
Qed.
End StringCursorFold.
Print Assumptions StringCursorFold.decoded.
Print Assumptions StringCursorFold.get_present.
