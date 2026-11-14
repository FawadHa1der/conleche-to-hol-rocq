(** Exact newline locality of source string bodies, UTF-8/escape verdicts,
    quoted naturals and the four binder-info literals. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanLineLocal ScanScalarLocal.
Import ListNotations ScanTypes ScanLineLocal.
Unset Implicit Arguments.
Module ScanStringLocal.
Lemma body_cons:forall c rest,Scan.naiveStrBody(c::rest)=
 if c=?34 then Some([],rest)else if c=?92 then
 match rest with []=>None|d::tail=>if d<?32 then None else
 match Scan.naiveStrBody tail with Some(body,r)=>Some(92::d::body,r)|None=>None end end
 else if c<?32 then None else
 match Scan.naiveStrBody rest with Some(body,r)=>Some(c::body,r)|None=>None end.
Proof. intros c rest;do 92(destruct c as[|c];[reflexivity|]);destruct c;reflexivity. Qed.
Theorem body:forall l,
 (forall x,Scan.naiveStrBody(l++10::x)=None)\/
 exists value rest,Suffix rest l/\forall x,Scan.naiveStrBody(l++10::x)=Some(value,rest++10::x).
Proof.
 assert(bounded:forall n l,List.length l<n->
 (forall x,Scan.naiveStrBody(l++10::x)=None)\/
 exists value rest,Suffix rest l/\forall x,Scan.naiveStrBody(l++10::x)=Some(value,rest++10::x)).
 { intro n;induction n as[|n ih];intros l bound;[lia|].
   destruct l as[|c l];[left;reflexivity|].
   destruct(c=?34)eqn:quote.
   - right;exists[],l;split;[apply suffix_cons|intro x;cbn[app];rewrite body_cons,quote;reflexivity].
   - destruct(c=?92)eqn:slash.
     + destruct l as[|d l];[left;intro x;cbn[app];rewrite body_cons,quote,slash;reflexivity|].
       destruct(d<?32)eqn:control.
       * left;intro x;cbn[app];rewrite body_cons,quote,slash;cbn beta iota;rewrite control;reflexivity.
       * destruct(ih l ltac:(cbn in bound;lia))as[failed|[value[rest[suffix same]]]].
         -- left;intro x;cbn[app];rewrite body_cons,quote,slash;cbn beta iota;rewrite control,failed;reflexivity.
         -- right;exists(92::d::value),rest;split.
            ++ eapply suffix_trans;[exact suffix|eapply suffix_trans;apply suffix_cons].
            ++ intro x;cbn[app];rewrite body_cons,quote,slash;cbn beta iota;rewrite control,same;reflexivity.
     + destruct(c<?32)eqn:control.
       * left;intro x;cbn[app];rewrite body_cons,quote,slash,control;reflexivity.
       * destruct(ih l ltac:(cbn in bound;lia))as[failed|[value[rest[suffix same]]]].
         -- left;intro x;cbn[app];rewrite body_cons,quote,slash,control,failed;reflexivity.
         -- right;exists(c::value),rest;split;[eapply suffix_trans;[exact suffix|apply suffix_cons]|].
            intro x;cbn[app];rewrite body_cons,quote,slash,control,same;reflexivity. }
 intro l;apply(bounded(S(List.length l))l);lia.
Qed.
Lemma string_cons:forall c rest,Scan.naiveStr(c::rest)=
 if c=?34 then match Scan.naiveStrBody rest with
 |None=>err expectedString(c::rest)
 |Some(body,tail)=>if existsb(Nat.eqb 92)body then match Scan.unescape body with
   |Some s=>if Scan.validUTF8 s then ok s tail else err badEscape(c::rest)
   |None=>err badEscape(c::rest)end
   else if Scan.validUTF8 body then ok body tail else err badUtf8(c::rest)
 end else err expectedString(c::rest).
Proof. intros c rest;do 34(destruct c as[|c];[reflexivity|]);destruct c;reflexivity. Qed.
Theorem string:Holds Scan.naiveStr.
Proof.
 intros l none;destruct l as[|c l].
 - exists(err expectedString[]);split;[apply suffix_refl|reflexivity].
 - destruct(c=?34)eqn:quote.
   + destruct(body l)as[failed|[value[rest[suffix same]]]].
     * exists(err expectedString(c::l));split;[apply suffix_refl|intro x;cbn[app];rewrite string_cons,quote,failed;reflexivity].
     * pose proof(suffix_trans rest l(c::l)suffix(suffix_cons c l))as outside.
       destruct(existsb(Nat.eqb 92)value)eqn:escaped.
       -- destruct(Scan.unescape value)as[s|]eqn:decoded.
          ++ destruct(Scan.validUTF8 s)eqn:valid.
             ** exists(ok s rest);split;[exact outside|intro x;cbn[app];rewrite string_cons,quote,same,escaped,decoded,valid;reflexivity].
             ** exists(err badEscape(c::l));split;[apply suffix_refl|intro x;cbn[app];rewrite string_cons,quote,same,escaped,decoded,valid;reflexivity].
          ++ exists(err badEscape(c::l));split;[apply suffix_refl|intro x;cbn[app];rewrite string_cons,quote,same,escaped,decoded;reflexivity].
       -- destruct(Scan.validUTF8 value)eqn:valid.
          ++ exists(ok value rest);split;[exact outside|intro x;cbn[app];rewrite string_cons,quote,same,escaped,valid;reflexivity].
          ++ exists(err badUtf8(c::l));split;[apply suffix_refl|intro x;cbn[app];rewrite string_cons,quote,same,escaped,valid;reflexivity].
   + exists(err expectedString(c::l));split;[apply suffix_refl|intro x;cbn[app];rewrite string_cons,quote;reflexivity].
Qed.
Lemma quoted_cons:forall c rest,Scan.naiveQuotedNat(c::rest)=
 if c=?34 then match Scan.takeWhile Scan.isDigit rest,Scan.dropWhile Scan.isDigit rest with
 |[],_=>err badNatVal(c::rest)|ds,34::tail=>ok(Scan.digitsVal ds)tail|_,_=>err badNatVal(c::rest)end
 else err badNatVal(c::rest).
Proof. intros c rest;do 34(destruct c as[|c];[reflexivity|]);destruct c;reflexivity. Qed.
Lemma quoted_end:forall ds c rest failure,
 (match c::rest with 34::tail=>ok(Scan.digitsVal ds)tail|_=>err badNatVal failure end)=
 if c=?34 then ok(Scan.digitsVal ds)rest else err badNatVal failure.
Proof. intros ds c rest failure;do 34(destruct c as[|c];[reflexivity|]);destruct c;reflexivity. Qed.
Theorem quoted:Holds Scan.naiveQuotedNat.
Proof.
 intros l none;destruct l as[|c l].
 - exists(err badNatVal[]);split;[apply suffix_refl|reflexivity].
 - destruct(c=?34)eqn:quote.
   + destruct(Scan.takeWhile Scan.isDigit l)as[|d ds]eqn:digits.
     * exists(err badNatVal(c::l));split;[apply suffix_refl|].
       intro x;cbn[app];rewrite quoted_cons,quote,take_append by reflexivity;rewrite digits;reflexivity.
     * pose proof(suffix_drop Scan.isDigit l)as dropped.
       destruct(Scan.dropWhile Scan.isDigit l)as[|e rest]eqn:tail.
       -- exists(err badNatVal(c::l));split;[apply suffix_refl|].
          intro x;cbn[app];rewrite quoted_cons,quote,take_append,drop_append by reflexivity;rewrite digits,tail;reflexivity.
       -- destruct(e=?34)eqn:close.
          ++ exists(ok(Scan.digitsVal(d::ds))rest);split.
             ** eapply suffix_trans;[apply suffix_cons|eapply suffix_trans;[exact dropped|apply suffix_cons]].
             ** intro x;cbn[app];rewrite quoted_cons,quote,take_append,drop_append by reflexivity;rewrite digits,tail;cbn[app];rewrite quoted_end,close;reflexivity.
          ++ exists(err badNatVal(c::l));split;[apply suffix_refl|].
             intro x;cbn[app];rewrite quoted_cons,quote,take_append,drop_append by reflexivity;rewrite digits,tail;cbn[app];rewrite quoted_end,close;reflexivity.
   + exists(err badNatVal(c::l));split;[apply suffix_refl|intro x;cbn[app];rewrite quoted_cons,quote;reflexivity].
Qed.
Lemma binder_cons:forall c rest,Scan.naiveBinderInfo(c::rest)=
 if c=?34 then
 match Scan.naiveLit "default""" rest with Some r=>ok tt r|None=>
 match Scan.naiveLit "implicit""" rest with Some r=>ok tt r|None=>
 match Scan.naiveLit "strictImplicit""" rest with Some r=>ok tt r|None=>
 match Scan.naiveLit "instImplicit""" rest with Some r=>ok tt r|None=>err badBinderInfo(c::rest)end end end end
 else err badBinderInfo(c::rest).
Proof. intros c rest;do 34(destruct c as[|c];[reflexivity|]);destruct c;reflexivity. Qed.
Theorem binder:Holds Scan.naiveBinderInfo.
Proof.
 intros l none;destruct l as[|c l].
 - exists(err badBinderInfo[]);split;[apply suffix_refl|reflexivity].
 - destruct(c=?34)eqn:quote;[|exists(err badBinderInfo(c::l));split;[apply suffix_refl|intro x;cbn[app];rewrite binder_cons,quote;reflexivity]].
   destruct(ScanScalarLocal.literal(bytes "default""")ltac:(vm_compute;intuition discriminate)l)as[failed1|[rest[suffix same]]].
   2:{exists(ok tt rest);split;[eapply suffix_trans;[exact suffix|apply suffix_cons]|intro x;cbn[app];rewrite binder_cons,quote;unfold Scan.naiveLit;rewrite same;reflexivity]. }
   destruct(ScanScalarLocal.literal(bytes "implicit""")ltac:(vm_compute;intuition discriminate)l)as[failed2|[rest[suffix same]]].
   2:{exists(ok tt rest);split;[eapply suffix_trans;[exact suffix|apply suffix_cons]|intro x;cbn[app];rewrite binder_cons,quote;unfold Scan.naiveLit;rewrite failed1,same;reflexivity]. }
   destruct(ScanScalarLocal.literal(bytes "strictImplicit""")ltac:(vm_compute;intuition discriminate)l)as[failed3|[rest[suffix same]]].
   2:{exists(ok tt rest);split;[eapply suffix_trans;[exact suffix|apply suffix_cons]|intro x;cbn[app];rewrite binder_cons,quote;unfold Scan.naiveLit;rewrite failed1,failed2,same;reflexivity]. }
   destruct(ScanScalarLocal.literal(bytes "instImplicit""")ltac:(vm_compute;intuition discriminate)l)as[failed4|[rest[suffix same]]].
   + exists(err badBinderInfo(c::l));split;[apply suffix_refl|intro x;cbn[app];rewrite binder_cons,quote;unfold Scan.naiveLit;rewrite failed1,failed2,failed3,failed4;reflexivity].
   + exists(ok tt rest);split;[eapply suffix_trans;[exact suffix|apply suffix_cons]|intro x;cbn[app];rewrite binder_cons,quote;unfold Scan.naiveLit;rewrite failed1,failed2,failed3,same;reflexivity].
Qed.
End ScanStringLocal.
Print Assumptions ScanStringLocal.string.
Print Assumptions ScanStringLocal.quoted.
Print Assumptions ScanStringLocal.binder.
