(** Direct machine-index hints control, with source cursor additions and
    key-length subtraction made explicitly modular. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorLiteral ScanCursorResult ScanCursorKey
 ScanFastKey ScanFastKeyWord ScanFastKeyWordProof ScanCursorNumber ScanCursorWord ScanCursorValue ScanCursorNumNameWord ScanCursorBinderInfo ScanCursorHints.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorHintsWord.
Definition regular(width:nat)(b:Bytes)(p:nat):Result HintsRec:=
 let ke:=ScanCursorKey.keyEnd b((p+1)mod width)in
 if ke=?0 then Failure badHints p else
 match ScanFastKeyWord.keyAt width b p(ScanCursorNumNameWord.sub width ke((p+1)mod width))with
 |kRegular=>let v:=ScanCursorValue.valueAtWord width b p ke in
   if v=?p then Failure expectedColon p else
   let e:=ScanCursorNumber.numEnd b v in
   if e=?v then Failure expectedNat v else
   let q:=ScanCursor.skipWs b e in
   if ScanCursor.byteAt b q=?125 then Success(HRRegular(ScanCursorWord.readNatAt b v e))((q+1)mod width)
   else Failure expectedComma q
 |_=>Failure badHints p end.
Definition scanHints(width:nat)(b:Bytes)(i:nat):Result HintsRec:=
 if ScanCursor.byteAt b i=?34 then
   if ScanCursorLiteral.matchLit b((i+1)mod width)(bytes "abbrev""")0 then Success HRAbbrev((i+8)mod width)
   else if ScanCursorLiteral.matchLit b((i+1)mod width)(bytes "opaque""")0 then Success HROpaque((i+8)mod width)
   else Failure badHints i
 else if ScanCursor.byteAt b i=?123 then
   let p:=ScanCursor.skipWs b((i+1)mod width)in
   if negb(ScanCursor.byteAt b p=?34)then Failure badHints i else
   let ke:=ScanCursorKey.keyEnd b((p+1)mod width)in
   if ke=?0 then Failure badHints p else
   match ScanFastKeyWord.keyAt width b p(ScanCursorNumNameWord.sub width ke((p+1)mod width))with
   |kRegular=>let v:=ScanCursorValue.valueAtWord width b p ke in
     if v=?p then Failure expectedColon p else
     let e:=ScanCursorNumber.numEnd b v in
     if e=?v then Failure expectedNat v else
     let q:=ScanCursor.skipWs b e in
     if ScanCursor.byteAt b q=?125 then Success(HRRegular(ScanCursorWord.readNatAt b v e))((q+1)mod width)
     else Failure expectedComma q
   |_=>Failure badHints p end
 else Failure badHints i.
Theorem regular_refines:forall width b p,List.length b<width->p<List.length b->
 regular width b p=ScanCursorHints.regular b p.
Proof.
 intros width b p size inside;unfold regular,ScanCursorHints.regular.
 try rewrite(Nat.mod_small(p+1)width)by lia.
 destruct(ScanCursorKey.keyEnd b(p+1)=?0)eqn:failed;[reflexivity|].
 apply Nat.eqb_neq in failed;destruct(ScanCursorKey.keyEnd_bounds b(p+1)failed)as[lo hi].
 try rewrite(Nat.mod_small(p+1)width)by lia.
 rewrite ScanCursorNumNameWord.sub_exact by lia.
 rewrite ScanFastKeyWordProof.natural_refinement by lia.
 destruct(ScanFastKey.keyAt b p(ScanCursorKey.keyEnd b(p+1)-(p+1)));try reflexivity.
 rewrite ScanCursorValue.word_refines by assumption.
 destruct(ScanCursorValue.valueAt b p(ScanCursorKey.keyEnd b(p+1))=?p);[reflexivity|].
 destruct(ScanCursorNumber.numEnd b(ScanCursorValue.valueAt b p(ScanCursorKey.keyEnd b(p+1)))=?ScanCursorValue.valueAt b p(ScanCursorKey.keyEnd b(p+1)));[reflexivity|].
 match goal with|-context[ScanCursor.byteAt ?array ?q=?125]=>
 destruct(ScanCursor.byteAt array q=?125)eqn:closing;[|reflexivity];
 apply Nat.eqb_eq in closing;pose proof(ScanCursorValue.byte_inside array q 125 ltac:(lia)closing)as last;
 rewrite Nat.mod_small by lia;reflexivity end.
Qed.
Theorem located_refines:forall width b i,List.length b<width->
 scanHints width b i=ScanCursorHints.scanHints b i.
Proof.
 intros width b i size;unfold scanHints,ScanCursorHints.scanHints.
 destruct(ScanCursor.byteAt b i=?34)eqn:quote.
 - apply Nat.eqb_eq in quote;pose proof(ScanCursorValue.byte_inside b i 34 ltac:(lia)quote)as inside.
   rewrite(Nat.mod_small(i+1)width)by lia.
   destruct(ScanCursorLiteral.matchLit b(i+1)(bytes "abbrev""")0)eqn:abbrev.
   + pose proof(ScanCursorBinderInfo.matching_bound b(i+1)(bytes "abbrev""")ltac:(vm_compute;lia)abbrev)as bound.
     cbn[bytes List.length]in bound;rewrite Nat.mod_small by lia;reflexivity.
   + destruct(ScanCursorLiteral.matchLit b(i+1)(bytes "opaque""")0)eqn:opaque;[|reflexivity].
     pose proof(ScanCursorBinderInfo.matching_bound b(i+1)(bytes "opaque""")ltac:(vm_compute;lia)opaque)as bound.
     cbn[bytes List.length]in bound;rewrite Nat.mod_small by lia;reflexivity.
 - destruct(ScanCursor.byteAt b i=?123)eqn:object;[|reflexivity].
   apply Nat.eqb_eq in object;pose proof(ScanCursorValue.byte_inside b i 123 ltac:(lia)object)as inside.
   rewrite(Nat.mod_small(i+1)width)by lia.
   destruct(negb(ScanCursor.byteAt b(ScanCursor.skipWs b(i+1))=?34))eqn:head;[reflexivity|].
   apply negb_false_iff,Nat.eqb_eq in head.
   change(regular width b(ScanCursor.skipWs b(i+1))=ScanCursorHints.regular b(ScanCursor.skipWs b(i+1))).
   apply regular_refines;[assumption|apply(ScanCursorValue.byte_inside b _ 34 ltac:(lia)head)].
Qed.
Theorem list_refines:forall width b i,List.length b<width->
 erase b(scanHints width b i)=Scan.naiveHints(skipn i b).
Proof. intros;rewrite located_refines by assumption;apply ScanCursorHints.refines. Qed.
End ScanCursorHintsWord.
Print Assumptions ScanCursorHintsWord.list_refines.
