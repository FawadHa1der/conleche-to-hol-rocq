(** Direct Fast variant-valued hints reader: two literal spellings or a
    one-field regular object, preserving the source error cursor. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorLiteral ScanCursorResult ScanCursorKey
 ScanFastKey ScanFastKeyProof ScanFastKeyCorrespondence ScanCursorNumber ScanCursorWord ScanCursorValue ScanCursorQuotedNat ScanCursorNatList.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorHints.
Definition regular(b:Bytes)(p:nat):Result HintsRec:=
 let ke:=ScanCursorKey.keyEnd b(p+1)in
 if ke=?0 then Failure badHints p else
 match ScanFastKey.keyAt b p(ke-(p+1))with
 |kRegular=>let v:=ScanCursorValue.valueAt b p ke in
   if v=?p then Failure expectedColon p else
   let e:=ScanCursorNumber.numEnd b v in
   if e=?v then Failure expectedNat v else
   let q:=ScanCursor.skipWs b e in
   if ScanCursor.byteAt b q=?125 then Success(HRRegular(ScanCursorWord.readNatAt b v e))(q+1)
   else Failure expectedComma q
 |_=>Failure badHints p end.
Definition scanHints(b:Bytes)(i:nat):Result HintsRec:=
 if ScanCursor.byteAt b i=?34 then
   if ScanCursorLiteral.matchLit b(i+1)(bytes "abbrev""")0 then Success HRAbbrev(i+8)
   else if ScanCursorLiteral.matchLit b(i+1)(bytes "opaque""")0 then Success HROpaque(i+8)
   else Failure badHints i
 else if ScanCursor.byteAt b i=?123 then
   let p:=ScanCursor.skipWs b(i+1)in
   if negb(ScanCursor.byteAt b p=?34)then Failure badHints i else
   let ke:=ScanCursorKey.keyEnd b(p+1)in
   if ke=?0 then Failure badHints p else
   match ScanFastKey.keyAt b p(ke-(p+1))with
   |kRegular=>let v:=ScanCursorValue.valueAt b p ke in
     if v=?p then Failure expectedColon p else
     let e:=ScanCursorNumber.numEnd b v in
     if e=?v then Failure expectedNat v else
     let q:=ScanCursor.skipWs b e in
     if ScanCursor.byteAt b q=?125 then Success(HRRegular(ScanCursorWord.readNatAt b v e))(q+1)
     else Failure expectedComma q
   |_=>Failure badHints p end
 else Failure badHints i.
Lemma close_refines:forall b q n,
 erase b(if ScanCursor.byteAt b q=?125 then Success(HRRegular n)(q+1)else Failure expectedComma q)=
 match skipn q b with 125::rest=>ok(HRRegular n)rest|tail=>err expectedComma tail end.
Proof.
 intros b q n;destruct(skipn q b)as[|c rest]eqn:suffix.
 - rewrite(ScanCursorQuotedNat.suffix_byte b q),suffix;cbn[nth Nat.eqb erase];rewrite suffix;reflexivity.
 - destruct(ScanCursor.suffix_head b q c rest suffix)as[head tail].
   rewrite head;destruct(c=?125)eqn:closing.
   + apply Nat.eqb_eq in closing;rewrite closing;cbn[erase];rewrite Nat.add_1_r,tail;reflexivity.
   + apply Nat.eqb_neq in closing;cbn[erase];rewrite suffix.
     do 125(destruct c as[|c];[reflexivity|]);destruct c as[|c];[contradiction|reflexivity].
Qed.
Definition reference_regular(p tail:Bytes):NRes HintsRec:=
 match Scan.naiveKeyBody tail with
 |None=>err badHints p
 |Some(key,r1)=>match Scan.keyOf key with
   |kRegular=>match Scan.naiveValue r1 with
     |None=>err expectedColon p
     |Some lv=>match Scan.naiveNum lv with
       |None=>err expectedNat lv
       |Some(n,r2)=>match Scan.dropWhile Scan.isWs r2 with
         |125::rest=>ok(HRRegular n)rest|q=>err expectedComma q end end end
   |_=>err badHints p end end.
Theorem regular_refines:forall b p,p<List.length b->
 erase b(regular b p)=reference_regular(skipn p b)(skipn(p+1)b).
Proof.
 intros b p inside;unfold regular,reference_regular.
 pose proof(ScanCursorKey.keyEnd_exact b(p+1)ltac:(lia))as keybody.
 destruct(ScanCursorKey.keyEnd b(p+1)=?0)eqn:failed.
 - cbn zeta in keybody;rewrite failed in keybody;rewrite keybody;reflexivity.
 - apply Nat.eqb_neq in failed;destruct(ScanCursorKey.keyEnd_bounds b(p+1)failed)as[lo hi].
   assert(nonzero:(ScanCursorKey.keyEnd b(p+1)=?0)=false)by(apply Nat.eqb_neq;assumption).
   cbn zeta in keybody;rewrite nonzero in keybody;rewrite keybody.
   pose proof(ScanFastKeyCorrespondence.keyAt_refines b p(ScanCursorKey.keyEnd b(p+1)-(p+1))ltac:(lia))as classifier.
   unfold ScanFastKeyProof.slice in classifier;rewrite <-classifier.
   destruct(ScanFastKey.keyAt b p(ScanCursorKey.keyEnd b(p+1)-(p+1)));try reflexivity.
   pose proof(ScanCursorValue.refines b p(ScanCursorKey.keyEnd b(p+1))ltac:(lia)hi)as valuebody.
   replace(ScanCursorKey.keyEnd b(p+1)+1)with(S(ScanCursorKey.keyEnd b(p+1)))in valuebody by lia.
   rewrite valuebody;destruct(ScanCursorValue.valueAt b p(ScanCursorKey.keyEnd b(p+1))=?p);[reflexivity|].
   set(v:=ScanCursorValue.valueAt b p(ScanCursorKey.keyEnd b(p+1))).
   pose proof(ScanCursorWord.number_refines b v)as number;unfold ScanCursorWord.number in number.
   destruct(ScanCursorNumber.numEnd b v=?v)eqn:empty.
   + cbn[option_map]in number;rewrite <-number;reflexivity.
   + cbn[option_map]in number;rewrite <-number.
     pose proof(ScanCursor.skip_suffix Scan.isWs b(ScanCursorNumber.numEnd b v))as skip.
     change(skipn(ScanCursor.skipWs b(ScanCursorNumber.numEnd b v))b=Scan.dropWhile Scan.isWs(skipn(ScanCursorNumber.numEnd b v)b))in skip.
     rewrite <-skip;apply close_refines.
Qed.
Theorem object_refines:forall b i,
 erase b(let p:=ScanCursor.skipWs b(i+1)in
   if negb(ScanCursor.byteAt b p=?34)then Failure badHints i else regular b p)=
 match Scan.dropWhile Scan.isWs(skipn(i+1)b)with
 |(34::tail) as p=>reference_regular p tail
 |_=>err badHints(skipn i b)end.
Proof.
 intros b i;pose proof(ScanCursor.skip_suffix Scan.isWs b(i+1))as skipped.
 change(skipn(ScanCursor.skipWs b(i+1))b=Scan.dropWhile Scan.isWs(skipn(i+1)b))in skipped.
 rewrite <-skipped;cbn zeta.
 remember(ScanCursor.skipWs b(i+1))as p eqn:position.
 destruct(skipn p b)as[|c rest]eqn:suffix.
 - rewrite(ScanCursorQuotedNat.suffix_byte b p),suffix;reflexivity.
 - destruct(ScanCursor.suffix_head b p c rest suffix)as[head tail].
   rewrite head;destruct(c=?34)eqn:quote;cbn[negb].
   + apply Nat.eqb_eq in quote;rewrite quote.
     assert(inside:p<List.length b)by(apply(ScanCursorValue.byte_inside b p 34 ltac:(lia));congruence).
     rewrite regular_refines by assumption;rewrite Nat.add_1_r,tail,suffix,quote;reflexivity.
   + apply Nat.eqb_neq in quote;cbn[erase].
     do 34(destruct c as[|c];[reflexivity|]);destruct c as[|c];[contradiction|reflexivity].
Qed.
Lemma nonhints:forall c rest,c<>34->c<>123->Scan.naiveHints(c::rest)=err badHints(c::rest).
Proof.
 intros c rest notquote notobject.
 do 34(destruct c as[|c];[reflexivity|]);destruct c as[|c];[contradiction|].
 do 88(destruct c as[|c];[reflexivity|]);destruct c as[|c];[contradiction|reflexivity].
Qed.
Theorem refines:forall b i,erase b(scanHints b i)=Scan.naiveHints(skipn i b).
Proof.
 intros b i;unfold scanHints.
 destruct(skipn i b)as[|c rest]eqn:suffix.
 - rewrite(ScanCursorQuotedNat.suffix_byte b i),suffix;cbn[nth Nat.eqb erase];rewrite suffix;reflexivity.
 - destruct(ScanCursor.suffix_head b i c rest suffix)as[head tail].
   rewrite head;destruct(c=?34)eqn:quote.
   + apply Nat.eqb_eq in quote;rewrite quote;cbn[Scan.naiveHints];unfold Scan.naiveLit.
     replace(S i)with(i+1)in tail by lia.
     destruct(ScanCursorLiteral.matchLit b(i+1)(bytes "abbrev""")0)eqn:abbrev.
     * apply ScanCursorLiteral.matchLit_success in abbrev;cbn[skipn]in abbrev;rewrite tail in abbrev.
       change(Scan.stripBytes(bytes "abbrev""")rest=Some(skipn(i+1+7)b))in abbrev.
       replace(i+1+7)with(i+8)in abbrev by lia;rewrite abbrev;reflexivity.
     * apply ScanCursorLiteral.matchLit_failure in abbrev;cbn[skipn]in abbrev;rewrite tail in abbrev;rewrite abbrev.
       destruct(ScanCursorLiteral.matchLit b(i+1)(bytes "opaque""")0)eqn:opaque.
       -- apply ScanCursorLiteral.matchLit_success in opaque;cbn[skipn]in opaque;rewrite tail in opaque.
          change(Scan.stripBytes(bytes "opaque""")rest=Some(skipn(i+1+7)b))in opaque.
          replace(i+1+7)with(i+8)in opaque by lia;rewrite opaque;reflexivity.
       -- apply ScanCursorLiteral.matchLit_failure in opaque;cbn[skipn]in opaque;rewrite tail in opaque;rewrite opaque.
          cbn[erase];rewrite suffix,quote;reflexivity.
   + destruct(c=?123)eqn:object.
     * apply Nat.eqb_eq in object;rewrite object.
       change(erase b(let p:=ScanCursor.skipWs b(i+1)in if negb(ScanCursor.byteAt b p=?34)then Failure badHints i else regular b p)=Scan.naiveHints(123::rest)).
       rewrite object_refines;replace(i+1)with(S i)by lia;rewrite tail,suffix,object;reflexivity.
     * apply Nat.eqb_neq in quote;apply Nat.eqb_neq in object;rewrite nonhints by assumption.
       cbn[erase];rewrite suffix;reflexivity.
Qed.
End ScanCursorHints.
Print Assumptions ScanCursorHints.refines.
