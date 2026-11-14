(** Direct Fast.lean scanQuotedNat, including exact error position and
    the actual readNat64/readNatAt value path. Leading zeroes are allowed
    here, as upstream specifies for the quoted natVal payload. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorWord.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorQuotedNat.
Definition scanQuotedNat(b:Bytes)(i:nat):Result nat:=
 if negb(ScanCursor.byteAt b i=?34)then Failure badNatVal i else
 let e:=ScanCursor.skipDigits b(i+1)in
 if(e=?i+1)||negb(ScanCursor.byteAt b e=?34)then Failure badNatVal i
 else Success(ScanCursorWord.readNatAt b(i+1)e)(e+1).
Lemma suffix_byte:forall b i,ScanCursor.byteAt b i=nth 0(skipn i b)0.
Proof. intros;rewrite nth_skipn,Nat.add_0_r;reflexivity. Qed.
Lemma nonquote:forall c rest,c<>34->Scan.naiveQuotedNat(c::rest)=err badNatVal(c::rest).
Proof.
 intros c rest different;do 34(destruct c as[|c];[reflexivity|]).
 destruct c as[|c];[contradiction|reflexivity].
Qed.
Theorem refines:forall b i,erase b(scanQuotedNat b i)=Scan.naiveQuotedNat(skipn i b).
Proof.
 intros b i;unfold scanQuotedNat.
 destruct(skipn i b)as[|c rest]eqn:suffix.
 - rewrite(suffix_byte b i),suffix;cbn[nth Nat.eqb negb erase];rewrite suffix;reflexivity.
 - destruct(ScanCursor.suffix_head b i c rest suffix)as[head tail].
   rewrite head;destruct(c=?34)eqn:quote;cbn[negb].
   + apply Nat.eqb_eq in quote;rewrite quote in *;cbn[Scan.naiveQuotedNat].
     pose proof(ScanCursor.skip_index Scan.isDigit b(i+1))as boundary.
     pose proof(ScanCursor.skip_suffix Scan.isDigit b(i+1))as remainder.
     replace(S i)with(i+1)in tail by lia.
     rewrite tail in boundary,remainder.
     remember(Scan.takeWhile Scan.isDigit rest)as ds eqn:digits.
     destruct ds as[|d ds].
     * cbn[length]in boundary;rewrite Nat.add_0_r in boundary.
       change(ScanCursor.skipDigits b(i+1)=i+1)in boundary.
       rewrite boundary,Nat.eqb_refl;cbn[orb erase];rewrite suffix;reflexivity.
     * assert(nonempty:(ScanCursor.skipDigits b(i+1)=?i+1)=false).
       { apply Nat.eqb_neq;cbn[length]in boundary;unfold ScanCursor.skipDigits;lia. }
       rewrite nonempty;cbn[orb].
       destruct(Scan.dropWhile Scan.isDigit rest)as[|last after]eqn:dropped.
       -- rewrite(suffix_byte b(ScanCursor.skipDigits b(i+1))).
          change(skipn(ScanCursor.skipDigits b(i+1))b=[])in remainder.
          rewrite remainder;cbn[nth Nat.eqb negb erase];rewrite suffix;reflexivity.
       -- destruct(ScanCursor.suffix_head b(ScanCursor.skipDigits b(i+1))last after remainder)as[closing after_suffix].
          rewrite closing;destruct(last=?34)eqn:isquote;cbn[negb].
          ++ apply Nat.eqb_eq in isquote;rewrite isquote in *.
             rewrite ScanCursorWord.readNatAt_digits,ScanCursor.readNat_zero,tail,<-digits.
             cbn[erase];replace(ScanCursor.skipDigits b(i+1)+1)with(S(ScanCursor.skipDigits b(i+1)))by lia.
             rewrite after_suffix;reflexivity.
          ++ cbn[erase];rewrite suffix.
             apply Nat.eqb_neq in isquote.
             do 34(destruct last as[|last];[reflexivity|]).
             destruct last as[|last];[contradiction|reflexivity].
   + apply Nat.eqb_neq in quote;rewrite nonquote by assumption;cbn[erase];rewrite suffix;reflexivity.
Qed.
Theorem error_position:forall b i tag position,scanQuotedNat b i=Failure tag position->
 tag=badNatVal/\position=i.
Proof.
 intros b i tag position run;unfold scanQuotedNat in run.
 destruct(negb(ScanCursor.byteAt b i=?34));[inversion run;auto|].
 destruct((ScanCursor.skipDigits b(i+1)=?i+1)||negb(ScanCursor.byteAt b(ScanCursor.skipDigits b(i+1))=?34));inversion run;auto.
Qed.
Lemma quote_inside:forall b i,ScanCursor.byteAt b i=34->i<length b.
Proof.
 intros b i quote;destruct(Nat.lt_ge_cases i(length b))as[inside|outside];[assumption|].
 unfold ScanCursor.byteAt in quote;rewrite nth_overflow in quote by assumption;discriminate.
Qed.
Theorem success_bounds:forall b i value next,scanQuotedNat b i=Success value next->
 i<next/\next<=length b.
Proof.
 intros b i value next run;unfold scanQuotedNat in run.
 destruct(negb(ScanCursor.byteAt b i=?34))eqn:head;[discriminate|].
 destruct((ScanCursor.skipDigits b(i+1)=?i+1)||negb(ScanCursor.byteAt b(ScanCursor.skipDigits b(i+1))=?34))eqn:stop;[discriminate|].
 inversion run;subst value next;apply orb_false_iff in stop;destruct stop as[nonempty closing].
 apply negb_false_iff,Nat.eqb_eq in closing;apply quote_inside in closing.
 pose proof(proj1(ScanCursor.skip_bounds Scan.isDigit b(i+1)))as lower.
 unfold ScanCursor.skipDigits in *;lia.
Qed.
Definition scanQuotedNatWord(width:nat)(b:Bytes)(i:nat):Result nat:=
 if negb(ScanCursor.byteAt b i=?34)then Failure badNatVal i else
 let j:=(i+1)mod width in let e:=ScanCursor.skipDigits b j in
 if(e=?j)||negb(ScanCursor.byteAt b e=?34)then Failure badNatVal i
 else Success(ScanCursorWord.readNatAt b j e)((e+1)mod width).
Theorem word_refines:forall width b i,length b<width->
 scanQuotedNatWord width b i=scanQuotedNat b i.
Proof.
 intros width b i size;unfold scanQuotedNatWord,scanQuotedNat.
 destruct(negb(ScanCursor.byteAt b i=?34))eqn:head;[reflexivity|].
 apply negb_false_iff,Nat.eqb_eq in head;apply quote_inside in head.
 assert(step:(i+1)mod width=i+1)by(apply Nat.mod_small;lia).
 rewrite step;cbn zeta.
 destruct((ScanCursor.skipDigits b(i+1)=?i+1)||negb(ScanCursor.byteAt b(ScanCursor.skipDigits b(i+1))=?34))eqn:stop;[reflexivity|].
 apply orb_false_iff in stop;destruct stop as[nonempty closing].
 apply negb_false_iff,Nat.eqb_eq in closing;apply quote_inside in closing.
 rewrite Nat.mod_small by lia;reflexivity.
Qed.
Theorem word_list_refines:forall width b i,length b<width->
 erase b(scanQuotedNatWord width b i)=Scan.naiveQuotedNat(skipn i b).
Proof. intros;rewrite word_refines by assumption;apply refines. Qed.
Example leading_zeroes:scanQuotedNat[34;48;48;55;34]0=Success 7 5.
Proof. vm_compute;reflexivity. Qed.
Example empty_digits:scanQuotedNat[34;34]0=Failure badNatVal 0.
Proof. vm_compute;reflexivity. Qed.
End ScanCursorQuotedNat.
Print Assumptions ScanCursorQuotedNat.refines.
Print Assumptions ScanCursorQuotedNat.error_position.
Print Assumptions ScanCursorQuotedNat.word_list_refines.
