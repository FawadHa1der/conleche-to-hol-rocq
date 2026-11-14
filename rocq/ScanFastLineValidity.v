(** Actual complete Fast records carry the UTF8 invariant that makes the
    reconstructor's byte-to-String failure arm unreachable. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import ScanTypes Scan ScanCursorResult ScanCursorLineForward ScanFastLine ScanStringValidity.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanFastLineValidity.
Theorem line:forall width b i value next,List.length b<width->Forall(fun c=>c<256)b->
 ScanFastLine.scanLineFwd width b i=Success value next->ScanStringValidity.record value.
Proof.
 intros width b i value next size bytes accepted.
 pose proof(ScanFastLine.refines width b i size bytes)as reading.
 pose proof(ScanStringValidity.line(skipn i b))as valid.
 rewrite <-reading,accepted in valid;destruct next;exact valid.
Qed.
Theorem record:forall width b value next,List.length b<width->Forall(fun c=>c<256)b->
 ScanFastLine.scanRecord width b=Success value next->ScanStringValidity.record value.
Proof.
 intros width b value next size bytes accepted.
 pose proof(ScanFastLine.record_refines width b size bytes)as reading.
 pose proof(ScanStringValidity.scanRecord b)as valid.
 rewrite <-reading,accepted in valid;exact valid.
Qed.
Theorem literal:forall width b i n s next,List.length b<width->Forall(fun c=>c<256)b->
 ScanFastLine.scanLineFwd width b i=Success(LRExpr n(ERStrVal s))next->
 exists chars,Scan.decodeUTF8 s=Some chars.
Proof.
 intros width b i n s next size bytes accepted.
 pose proof(line width b i(LRExpr n(ERStrVal s))next size bytes accepted)as valid.
 change(Scan.validUTF8 s=true)in valid;unfold Scan.validUTF8 in valid.
 destruct(Scan.decodeUTF8 s)as[chars|]eqn:decoded;[eauto|discriminate].
Qed.
Theorem word64_literal:forall b i n s next,List.length b<Nat.pow 2 64->Forall(fun c=>c<256)b->
 ScanFastLine.scanLine64 b i=Success(LRExpr n(ERStrVal s))next->exists chars,Scan.decodeUTF8 s=Some chars.
Proof. apply literal. Qed.
End ScanFastLineValidity.
Print Assumptions ScanFastLineValidity.word64_literal.
