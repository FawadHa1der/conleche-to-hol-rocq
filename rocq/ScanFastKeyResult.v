(** Exact key/suffix/classifier agreement at the cursor returned by the
    actual indexed key scan. The 64-bit machine specialization is explicit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorKey
  ScanFastKeyProof ScanFastKeyWord ScanFastKeyWordProof.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ScanFastKeyResult.
Definition keyAt64(b:Bytes)(i kl:nat):Key:=ScanFastKeyWord.keyAt(Nat.pow 2 64)b i kl.
Theorem keyAt64_refines:forall b i kl,i+1+kl<length b->length b<Nat.pow 2 64->
 keyAt64 b i kl=Scan.keyOf(ScanFastKeyProof.slice b i kl).
Proof. intros;apply ScanFastKeyWordProof.keyAt_refines;assumption. Qed.
Theorem scanned_key:forall width b i,length b<width->ScanCursorKey.keyEnd b(i+1)<>0->
 let e:=ScanCursorKey.keyEnd b(i+1)in
 let kl:=e-(i+1)in
 Scan.naiveKeyBody(skipn(i+1)b)=Some(ScanFastKeyProof.slice b i kl,skipn(S e)b)/\
 ScanFastKeyWord.keyAt width b i kl=Scan.keyOf(ScanFastKeyProof.slice b i kl).
Proof.
 intros width b i size success;cbn zeta.
 pose proof(ScanCursorKey.keyEnd_bounds b(i+1)success)as[lo hi].
 split.
 - rewrite(ScanCursorKey.keyEnd_exact b(i+1)ltac:(lia));cbn zeta.
   assert(nonzero:(ScanCursorKey.keyEnd b(i+1)=?0)=false)by(apply Nat.eqb_neq;assumption).
   rewrite nonzero;reflexivity.
 - apply ScanFastKeyWordProof.keyAt_refines;lia.
Qed.
Theorem scanned_unknown:forall width b i,length b<width->ScanCursorKey.keyEnd b(i+1)<>0->
 let kl:=ScanCursorKey.keyEnd b(i+1)-(i+1)in
 (ScanFastKeyWord.keyAt width b i kl=kUnknown<->
 Scan.keyOf(ScanFastKeyProof.slice b i kl)=kUnknown).
Proof.
 intros width b i size success;cbn zeta.
 pose proof(ScanCursorKey.keyEnd_bounds b(i+1)success)as[lo hi].
 apply ScanFastKeyWordProof.unknown_iff;lia.
Qed.
Theorem scanned_result:forall width b i key rest,length b<width->
 Scan.naiveKeyBody(skipn(i+1)b)=Some(key,rest)->
 let e:=ScanCursorKey.keyEnd b(i+1)in
 e<>0/\rest=skipn(S e)b/\
 ScanFastKeyWord.keyAt width b i(e-(i+1))=Scan.keyOf key.
Proof.
 intros width b i key rest size parsed;cbn zeta.
 assert(success:ScanCursorKey.keyEnd b(i+1)<>0).
 { intro failure;apply(ScanCursorKey.keyEnd_failure b(i+1)ltac:(lia))in failure;congruence. }
 pose proof(scanned_key width b i size success)as[body classifier].
 rewrite parsed in body;inversion body;subst key rest;auto.
Qed.
End ScanFastKeyResult.
Print Assumptions ScanFastKeyResult.keyAt64_refines.
Print Assumptions ScanFastKeyResult.scanned_result.
