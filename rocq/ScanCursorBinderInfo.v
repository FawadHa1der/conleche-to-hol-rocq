(** Direct Fast.lean binderInfo spelling switch. Failure remains the
    source zero sentinel; its checked result wrapper retains error position. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorLiteral ScanCursorResult ScanCursorQuotedNat.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorBinderInfo.
Definition scanBinderInfo(b:Bytes)(i:nat):nat:=
 if negb(ScanCursor.byteAt b i=?34)then 0
 else if ScanCursorLiteral.matchLit b(i+1)(bytes "default""")0 then i+9
 else if ScanCursorLiteral.matchLit b(i+1)(bytes "implicit""")0 then i+10
 else if ScanCursorLiteral.matchLit b(i+1)(bytes "strictImplicit""")0 then i+16
 else if ScanCursorLiteral.matchLit b(i+1)(bytes "instImplicit""")0 then i+14
 else 0.
Definition result(b:Bytes)(i:nat):Result unit:=
 let next:=scanBinderInfo b i in if next=?0 then Failure badBinderInfo i else Success tt next.
Lemma nonquote:forall c rest,c<>34->Scan.naiveBinderInfo(c::rest)=err badBinderInfo(c::rest).
Proof.
 intros c rest different;do 34(destruct c as[|c];[reflexivity|]).
 destruct c as[|c];[contradiction|reflexivity].
Qed.
Theorem refines:forall b i,erase b(result b i)=Scan.naiveBinderInfo(skipn i b).
Proof.
 intros b i;unfold result,scanBinderInfo.
 destruct(skipn i b)as[|c rest]eqn:suffix.
 - rewrite(ScanCursorQuotedNat.suffix_byte b i),suffix;cbn[nth Nat.eqb negb erase];rewrite suffix;reflexivity.
 - destruct(ScanCursor.suffix_head b i c rest suffix)as[head tail].
   rewrite head;destruct(c=?34)eqn:quote;cbn[negb].
   + apply Nat.eqb_eq in quote;rewrite quote in *;cbn[Scan.naiveBinderInfo];unfold Scan.naiveLit.
     replace(S i)with(i+1)in tail by lia.
     destruct(ScanCursorLiteral.matchLit b(i+1)(bytes "default""")0)eqn:dflt.
     * apply ScanCursorLiteral.matchLit_success in dflt;cbn[skipn]in dflt;rewrite tail in dflt.
       change(Scan.stripBytes(bytes "default""")rest=Some(skipn(i+1+8)b))in dflt.
       replace(i+1+8)with(i+9)in dflt by lia.
       rewrite dflt;assert(nz:(i+9=?0)=false)by(apply Nat.eqb_neq;lia);rewrite nz;reflexivity.
     * apply ScanCursorLiteral.matchLit_failure in dflt;cbn[skipn]in dflt;rewrite tail in dflt;rewrite dflt.
       destruct(ScanCursorLiteral.matchLit b(i+1)(bytes "implicit""")0)eqn:impl.
       -- apply ScanCursorLiteral.matchLit_success in impl;cbn[skipn]in impl;rewrite tail in impl.
          change(Scan.stripBytes(bytes "implicit""")rest=Some(skipn(i+1+9)b))in impl.
       replace(i+1+9)with(i+10)in impl by lia.
          rewrite impl;assert(nz:(i+10=?0)=false)by(apply Nat.eqb_neq;lia);rewrite nz;reflexivity.
       -- apply ScanCursorLiteral.matchLit_failure in impl;cbn[skipn]in impl;rewrite tail in impl;rewrite impl.
          destruct(ScanCursorLiteral.matchLit b(i+1)(bytes "strictImplicit""")0)eqn:strict.
          ++ apply ScanCursorLiteral.matchLit_success in strict;cbn[skipn]in strict;rewrite tail in strict.
             change(Scan.stripBytes(bytes "strictImplicit""")rest=Some(skipn(i+1+15)b))in strict.
       replace(i+1+15)with(i+16)in strict by lia.
             rewrite strict;assert(nz:(i+16=?0)=false)by(apply Nat.eqb_neq;lia);rewrite nz;reflexivity.
          ++ apply ScanCursorLiteral.matchLit_failure in strict;cbn[skipn]in strict;rewrite tail in strict;rewrite strict.
             destruct(ScanCursorLiteral.matchLit b(i+1)(bytes "instImplicit""")0)eqn:inst.
             ** apply ScanCursorLiteral.matchLit_success in inst;cbn[skipn]in inst;rewrite tail in inst.
                change(Scan.stripBytes(bytes "instImplicit""")rest=Some(skipn(i+1+13)b))in inst.
       replace(i+1+13)with(i+14)in inst by lia.
                rewrite inst;assert(nz:(i+14=?0)=false)by(apply Nat.eqb_neq;lia);rewrite nz;reflexivity.
             ** apply ScanCursorLiteral.matchLit_failure in inst;cbn[skipn]in inst;rewrite tail in inst;rewrite inst.
                cbn[Nat.eqb erase];rewrite suffix;reflexivity.
   + apply Nat.eqb_neq in quote;rewrite nonquote by assumption;cbn[Nat.eqb erase];rewrite suffix;reflexivity.
Qed.
Lemma matching_bound:forall b j lit,0<List.length lit->
 ScanCursorLiteral.matchLit b j lit 0=true->j+List.length lit<=List.length b.
Proof.
 intros b j lit nonempty matched;apply ScanCursorLiteral.matchLit_success in matched.
 cbn[skipn]in matched;pose proof(ScanCursorResult.strip_length _ _ _ matched)as bound.
 rewrite length_skipn in bound;lia.
Qed.
Ltac finish_match_bound :=
 match goal with h:ScanCursorLiteral.matchLit ?b ?j ?lit 0=true|-_=>
 let bound:=fresh"bound"in
 pose proof(matching_bound b j lit ltac:(vm_compute;lia)h)as bound;
 cbn[bytes List.length]in bound;lia end.
Theorem success_bounds:forall b i,scanBinderInfo b i<>0->
 i<scanBinderInfo b i/\scanBinderInfo b i<=List.length b.
Proof.
 intros b i nonzero;unfold scanBinderInfo in *;
 repeat match goal with|-context[if ?test then _ else _]=>destruct test eqn:? end;
 try contradiction.
 all: split;[lia|finish_match_bound].
Qed.
Theorem error_position:forall b i tag position,result b i=Failure tag position->
 tag=badBinderInfo/\position=i.
Proof.
 intros b i tag position run;unfold result in run;
 destruct(scanBinderInfo b i=?0);inversion run;auto.
Qed.
Theorem zero_iff:forall b i,scanBinderInfo b i=0<->
 Scan.naiveBinderInfo(skipn i b)=err badBinderInfo(skipn i b).
Proof.
 intros b i;rewrite <-refines;unfold result;destruct(scanBinderInfo b i=?0)eqn:zero.
 - apply Nat.eqb_eq in zero;split;auto.
 - apply Nat.eqb_neq in zero;split;[contradiction|discriminate].
Qed.
Definition scanBinderInfoWord(width:nat)(b:Bytes)(i:nat):nat:=
 if negb(ScanCursor.byteAt b i=?34)then 0
 else if ScanCursorLiteral.matchLit b((i+1)mod width)(bytes "default""")0 then(i+9)mod width
 else if ScanCursorLiteral.matchLit b((i+1)mod width)(bytes "implicit""")0 then(i+10)mod width
 else if ScanCursorLiteral.matchLit b((i+1)mod width)(bytes "strictImplicit""")0 then(i+16)mod width
 else if ScanCursorLiteral.matchLit b((i+1)mod width)(bytes "instImplicit""")0 then(i+14)mod width
 else 0.
Theorem word_refines:forall width b i,List.length b<width->
 scanBinderInfoWord width b i=scanBinderInfo b i.
Proof.
 intros width b i size;unfold scanBinderInfoWord,scanBinderInfo.
 destruct(negb(ScanCursor.byteAt b i=?34))eqn:head;[reflexivity|].
 apply negb_false_iff,Nat.eqb_eq in head;apply ScanCursorQuotedNat.quote_inside in head.
 assert(step:(i+1)mod width=i+1)by(apply Nat.mod_small;lia).
 rewrite step;
 repeat match goal with|-context[if ?test then _ else _]=>destruct test eqn:? end;
 try reflexivity;apply Nat.mod_small;finish_match_bound.
Qed.
Definition wordResult(width:nat)(b:Bytes)(i:nat):Result unit:=
 let next:=scanBinderInfoWord width b i in if next=?0 then Failure badBinderInfo i else Success tt next.
Theorem word_list_refines:forall width b i,List.length b<width->
 erase b(wordResult width b i)=Scan.naiveBinderInfo(skipn i b).
Proof. intros;unfold wordResult;rewrite word_refines by assumption;apply refines. Qed.
End ScanCursorBinderInfo.
Print Assumptions ScanCursorBinderInfo.refines.
Print Assumptions ScanCursorBinderInfo.zero_iff.
Print Assumptions ScanCursorBinderInfo.word_list_refines.
