(** Locality retains the corrected source hints error cursor, including the
    opening quote of an object key. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanLineLocal ScanScalarLocal.
Import ListNotations ScanTypes ScanLineLocal.
Unset Implicit Arguments.
Module ScanHintsLocal.
Lemma other:forall c rest,c<>34->c<>123->Scan.naiveHints(c::rest)=err badHints(c::rest).
Proof. intros c rest quote brace;do 123(destruct c as[|c];[first[reflexivity|contradiction]|]);destruct c;[contradiction|reflexivity]. Qed.
Lemma object_head:forall l,Scan.naiveHints(123::l)=
 match Scan.dropWhile Scan.isWs l with
 |[]=>err badHints(123::l)
 |d::p'=>if d=?34 then
   match Scan.naiveKeyBody p' with None=>err badHints(d::p')|Some(key,r1)=>
   match Scan.keyOf key with kRegular=>match Scan.naiveValue r1 with
     |None=>err expectedColon(d::p')|Some lv=>match Scan.naiveNum lv with
       |None=>err expectedNat lv|Some(n,r2)=>match Scan.dropWhile Scan.isWs r2 with
         |125::rest=>ok(HRRegular n)rest|q=>err expectedComma q end end end
     |_=>err badHints(d::p')end end
   else err badHints(123::l)end.
Proof. intro l;unfold Scan.naiveHints;destruct(Scan.dropWhile Scan.isWs l)as[|d p'];[reflexivity|];do 34(destruct d as[|d];[reflexivity|]);destruct d;reflexivity. Qed.
Lemma regular_end:forall c rest n,
 (match c::rest with 125::tail=>ok(HRRegular n)tail|q=>err expectedComma q end)=
 if c=?125 then ok(HRRegular n)rest else err expectedComma(c::rest).
Proof. intros c rest n;do 125(destruct c as[|c];[reflexivity|]);destruct c;reflexivity. Qed.
Theorem hints:Holds Scan.naiveHints.
Proof.
 intros l none;destruct l as[|c l].
 - exists(err badHints[]);split;[apply suffix_refl|reflexivity].
 - destruct(Nat.eq_dec c 34)as[quote|notquote].
   + subst c;destruct(ScanScalarLocal.literal(bytes "abbrev""")ltac:(vm_compute;intuition discriminate)l)as[failed1|[rest[suffix same]]].
     2:{exists(ok HRAbbrev rest);split;[eapply suffix_trans;[exact suffix|apply suffix_cons]|intro x;cbn[app Scan.naiveHints];unfold Scan.naiveLit;rewrite same;reflexivity]. }
     destruct(ScanScalarLocal.literal(bytes "opaque""")ltac:(vm_compute;intuition discriminate)l)as[failed2|[rest[suffix same]]].
     * exists(err badHints(34::l));split;[apply suffix_refl|intro x;cbn[app Scan.naiveHints];unfold Scan.naiveLit;rewrite failed1,failed2;reflexivity].
     * exists(ok HROpaque rest);split;[eapply suffix_trans;[exact suffix|apply suffix_cons]|intro x;cbn[app Scan.naiveHints];unfold Scan.naiveLit;rewrite failed1,same;reflexivity].
   + destruct(Nat.eq_dec c 123)as[brace|notbrace].
     2:{exists(err badHints(c::l));split;[apply suffix_refl|intro x;cbn[app];rewrite other by assumption;reflexivity]. }
     subst c;pose proof(suffix_drop Scan.isWs l)as p_suffix.
     destruct(Scan.dropWhile Scan.isWs l)as[|d p']eqn:dropped.
     * exists(err badHints(123::l));split;[apply suffix_refl|intro x;cbn[app];rewrite object_head,drop_append by reflexivity;rewrite dropped;reflexivity].
     * assert(outer:Suffix(d::p')(123::l))by(eapply suffix_trans;[exact p_suffix|apply suffix_cons]).
       destruct(d=?34)eqn:quote.
       2:{exists(err badHints(123::l));split;[apply suffix_refl|intro x;cbn[app];rewrite object_head,drop_append by reflexivity;rewrite dropped;cbn[app];rewrite quote;reflexivity]. }
       destruct(ScanScalarLocal.key p')as[failed|[key[r1[suffix1 readkey]]]].
       1:{exists(err badHints(d::p'));split;[exact outer|intro x;cbn[app];rewrite object_head,drop_append by reflexivity;rewrite dropped;cbn[app];rewrite quote,failed;reflexivity]. }
       destruct(Scan.keyOf key)eqn:selected;
       try(exists(err badHints(d::p'));split;[exact outer|intro x;cbn[app];rewrite object_head,drop_append by reflexivity;rewrite dropped;cbn[app];rewrite quote,readkey,selected;reflexivity]).
       destruct(ScanScalarLocal.value r1)as[failed|[lv[suffix2 readvalue]]].
       1:{exists(err expectedColon(d::p'));split;[exact outer|intro x;cbn[app];rewrite object_head,drop_append by reflexivity;rewrite dropped;cbn[app];rewrite quote,readkey,selected,failed;reflexivity]. }
       assert(lv_suffix:Suffix lv(123::l))by(eapply suffix_trans;[exact suffix2|eapply suffix_trans;[exact suffix1|eapply suffix_trans;[apply suffix_cons|exact outer]]]).
       destruct(ScanScalarLocal.number lv)as[failed|[n[r2[suffix3 readnumber]]]].
       1:{exists(err expectedNat lv);split;[exact lv_suffix|intro x;cbn[app];rewrite object_head,drop_append by reflexivity;rewrite dropped;cbn[app];rewrite quote,readkey,selected,readvalue,failed;reflexivity]. }
       assert(r2_suffix:Suffix r2(123::l))by(eapply suffix_trans;[exact suffix3|exact lv_suffix]).
       pose proof(suffix_drop Scan.isWs r2)as q_suffix.
       destruct(Scan.dropWhile Scan.isWs r2)as[|e rest]eqn:tail.
       -- exists(err expectedComma[]);split.
          ++ eapply suffix_trans;[exact q_suffix|exact r2_suffix].
          ++ intro x;cbn[app];rewrite object_head,drop_append by reflexivity;rewrite dropped;cbn[app];rewrite quote,readkey,selected,readvalue,readnumber,drop_append by reflexivity;rewrite tail;reflexivity.
       -- destruct(e=?125)eqn:close.
          ++ exists(ok(HRRegular n)rest);split.
             ** eapply suffix_trans;[apply suffix_cons|eapply suffix_trans;[exact q_suffix|exact r2_suffix]].
             ** intro x;cbn[app];rewrite object_head,drop_append by reflexivity;rewrite dropped;cbn[app];rewrite quote,readkey,selected,readvalue,readnumber,drop_append by reflexivity;rewrite tail;cbn[app];rewrite regular_end,close;reflexivity.
          ++ exists(err expectedComma(e::rest));split.
             ** eapply suffix_trans;[exact q_suffix|exact r2_suffix].
             ** intro x;cbn[app];rewrite object_head,drop_append by reflexivity;rewrite dropped;cbn[app];rewrite quote,readkey,selected,readvalue,readnumber,drop_append by reflexivity;rewrite tail;cbn[app];rewrite regular_end,close;reflexivity.
Qed.
End ScanHintsLocal.
Print Assumptions ScanHintsLocal.hints.
