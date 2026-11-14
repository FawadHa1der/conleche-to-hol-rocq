(** Direct Fast.lean valueAt: whitespace around the required colon,
    original-key cursor as failure sentinel, and bounded USize additions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorQuotedNat.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ScanCursorValue.
Definition valueAt(b:Bytes)(i ke:nat):nat:=
 let p:=ScanCursor.skipWs b(ke+1)in
 if ScanCursor.byteAt b p=?58 then ScanCursor.skipWs b(p+1)else i.
Lemma byte_inside:forall b i c,0<c->ScanCursor.byteAt b i=c->i<length b.
Proof.
 intros b i c positive eqn;destruct(Nat.lt_ge_cases i(length b))as[inside|outside];[assumption|].
 unfold ScanCursor.byteAt in eqn;rewrite nth_overflow in eqn by assumption;lia.
Qed.
Lemma bounds:forall b i ke,i<=ke->ke<length b->valueAt b i ke<>i->
 i<valueAt b i ke/\valueAt b i ke<=length b.
Proof.
 intros b i ke before closing nonempty;unfold valueAt in *.
 destruct(ScanCursor.byteAt b(ScanCursor.skipWs b(ke+1))=?58)eqn:colon;[|contradiction].
 apply Nat.eqb_eq in colon;pose proof(byte_inside b _ 58 ltac:(lia)colon)as inside.
 pose proof(ScanCursor.skip_bounds Scan.isWs b(ke+1))as[lo hi].
 pose proof(ScanCursor.skip_bounds Scan.isWs b(ScanCursor.skipWs b(ke+1)+1))as[lo' hi'].
 rewrite Nat.max_r in hi' by lia;unfold ScanCursor.skipWs in *;lia.
Qed.
Theorem refines:forall b i ke,i<=ke->ke<length b->
 Scan.naiveValue(skipn(ke+1)b)=
 if valueAt b i ke=?i then None else Some(skipn(valueAt b i ke)b).
Proof.
 intros b i ke before closing;unfold valueAt,Scan.naiveValue.
 pose proof(ScanCursor.skip_suffix Scan.isWs b(ke+1))as skipped.
 change(skipn(ScanCursor.skipWs b(ke+1))b=Scan.dropWhile Scan.isWs(skipn(ke+1)b))in skipped.
 rewrite <-skipped.
 remember(ScanCursor.skipWs b(ke+1))as p eqn:position.
 pose proof(proj1(ScanCursor.skip_bounds Scan.isWs b(ke+1)))as lower.
 change(ke+1<=ScanCursor.skipWs b(ke+1))in lower;rewrite <-position in lower.
 destruct(skipn p b)as[|c rest]eqn:suffix.
 - rewrite(ScanCursorQuotedNat.suffix_byte b p),suffix;cbn[nth Nat.eqb];rewrite Nat.eqb_refl;reflexivity.
 - destruct(ScanCursor.suffix_head b p c rest suffix)as[head tail].
   rewrite head;destruct(c=?58)eqn:colon.
   + apply Nat.eqb_eq in colon;rewrite colon;cbn.
     pose proof(proj1(ScanCursor.skip_bounds Scan.isWs b(p+1)))as next_lower.
     assert(different:(ScanCursor.skipWs b(p+1)=?i)=false).
     { apply Nat.eqb_neq;unfold ScanCursor.skipWs;lia. }
     rewrite different;pose proof(ScanCursor.skip_suffix Scan.isWs b(p+1))as after.
     replace(S p)with(p+1)in tail by lia;rewrite tail in after.
     f_equal;exact(eq_sym after).
   + apply Nat.eqb_neq in colon;rewrite Nat.eqb_refl.
     do 58(destruct c as[|c];[reflexivity|]);destruct c as[|c];[contradiction|reflexivity].
Qed.
Theorem failure_iff:forall b i ke,i<=ke->ke<length b->
 (valueAt b i ke=i<->Scan.naiveValue(skipn(ke+1)b)=None).
Proof.
 intros b i ke before closing;rewrite(refines b i ke before closing);destruct(valueAt b i ke=?i)eqn:same.
 - apply Nat.eqb_eq in same;split;auto.
 - apply Nat.eqb_neq in same;split;congruence.
Qed.
Definition valueAtWord(width:nat)(b:Bytes)(i ke:nat):nat:=
 let p:=ScanCursor.skipWs b((ke+1)mod width)in
 if ScanCursor.byteAt b p=?58 then ScanCursor.skipWs b((p+1)mod width)else i.
Theorem word_refines:forall width b i ke,ke<length b->length b<width->
 valueAtWord width b i ke=valueAt b i ke.
Proof.
 intros width b i ke closing size;unfold valueAtWord,valueAt.
 assert(step:(ke+1)mod width=ke+1)by(apply Nat.mod_small;lia).
 rewrite step;destruct(ScanCursor.byteAt b(ScanCursor.skipWs b(ke+1))=?58)eqn:colon;[|reflexivity].
 apply Nat.eqb_eq in colon;pose proof(byte_inside b _ 58 ltac:(lia)colon)as inside.
 rewrite Nat.mod_small by lia;reflexivity.
Qed.
End ScanCursorValue.
Print Assumptions ScanCursorValue.refines.
Print Assumptions ScanCursorValue.word_refines.
