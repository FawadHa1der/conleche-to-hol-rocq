(** Newline locality for the actual numeric, literal, boolean, key and colon
    readers, using their exact source failures and unconsumed suffixes. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursorNumber ScanLineLocal.
Import ListNotations ScanTypes ScanLineLocal.
Unset Implicit Arguments.
Module ScanScalarLocal.
Theorem number:forall l,
 (forall x,Scan.naiveNum(l++10::x)=None)\/
 exists value rest,Suffix rest l/\forall x,Scan.naiveNum(l++10::x)=Some(value,rest++10::x).
Proof.
 intro l;destruct(Scan.takeWhile Scan.isDigit l)as[|c ds]eqn:digits.
 - left;intro x;unfold Scan.naiveNum;rewrite take_append by reflexivity;rewrite digits;reflexivity.
 - assert(read:forall x,Scan.naiveNum(l++10::x)=
     if(c=?48)&&negb(List.length ds=?0)then None
     else Some(Scan.digitsVal(c::ds),Scan.dropWhile Scan.isDigit(l++10::x))).
   { intro x;apply ScanCursorNumber.naive_number_nonempty;rewrite take_append by reflexivity;exact digits. }
   destruct((c=?48)&&negb(List.length ds=?0))eqn:leading.
   + left;intro x;rewrite read;reflexivity.
   + right;exists(Scan.digitsVal(c::ds)),(Scan.dropWhile Scan.isDigit l);split;[apply suffix_drop|].
     intro x;rewrite read,drop_append by reflexivity;reflexivity.
Qed.
Theorem natural:Holds Scan.naiveNat.
Proof.
 intros l none;destruct(number l)as[failed|[value[rest[suffix same]]]].
 - exists(err expectedNat l);split;[apply suffix_refl|intro x;unfold Scan.naiveNat;rewrite failed;reflexivity].
 - exists(ok value rest);split;[exact suffix|intro x;unfold Scan.naiveNat;rewrite same;reflexivity].
Qed.
Theorem literal:forall pattern,~In 10 pattern->forall l,
 (forall x,Scan.stripBytes pattern(l++10::x)=None)\/
 exists rest,Suffix rest l/\forall x,Scan.stripBytes pattern(l++10::x)=Some(rest++10::x).
Proof.
 induction pattern as[|c pattern ih];intros none l.
 - right;exists l;split;[apply suffix_refl|reflexivity].
 - assert(head:c<>10)by(intro E;apply none;left;assumption).
   pose proof(no_newline_tail c pattern none)as tailnone.
   destruct l as[|d l].
   + left;intro x;cbn[app Scan.stripBytes];assert(no:(c=?10)=false)by(apply Nat.eqb_neq;assumption);rewrite no;reflexivity.
   + destruct(c=?d)eqn:eqhead.
     * destruct(ih tailnone l)as[failed|[rest[suffix same]]].
       -- left;intro x;cbn[app Scan.stripBytes];rewrite eqhead;apply failed.
       -- right;exists rest;split;[eapply suffix_trans;[exact suffix|apply suffix_cons]|].
          intro x;cbn[app Scan.stripBytes];rewrite eqhead;apply same.
     * left;intro x;cbn[app Scan.stripBytes];rewrite eqhead;reflexivity.
Qed.
Theorem boolean:Holds Scan.naiveBool.
Proof.
 intros l none.
 destruct(literal(bytes "true")ltac:(vm_compute;intuition discriminate)l)as[tfail|[rest[suffix same]]].
 - destruct(literal(bytes "false")ltac:(vm_compute;intuition discriminate)l)as[ffail|[rest[suffix same]]].
   + exists(err expectedBool l);split;[apply suffix_refl|].
     intro x;unfold Scan.naiveBool,Scan.naiveLit;rewrite tfail,ffail;reflexivity.
   + exists(ok false rest);split;[exact suffix|].
     intro x;unfold Scan.naiveBool,Scan.naiveLit;rewrite tfail,same;reflexivity.
 - exists(ok true rest);split;[exact suffix|].
   intro x;unfold Scan.naiveBool,Scan.naiveLit;rewrite same;reflexivity.
Qed.
Lemma key_cons:forall c rest,Scan.naiveKeyBody(c::rest)=
 if c=?34 then Some([],rest)else if(c<?32)||(c=?92)then None else
 match Scan.naiveKeyBody rest with Some(key,tail)=>Some(c::key,tail)|None=>None end.
Proof. intros c rest;do 34(destruct c as[|c];[reflexivity|]);destruct c;reflexivity. Qed.
Theorem key:forall l,
 (forall x,Scan.naiveKeyBody(l++10::x)=None)\/
 exists value rest,Suffix rest l/\forall x,Scan.naiveKeyBody(l++10::x)=Some(value,rest++10::x).
Proof.
 induction l as[|c l ih].
 - left;intro x;reflexivity.
 - destruct(c=?34)eqn:quote.
   + right;exists[],l;split;[apply suffix_cons|intro x;cbn[app];rewrite key_cons,quote;reflexivity].
   + destruct((c<?32)||(c=?92))eqn:bad.
     * left;intro x;cbn[app];rewrite key_cons,quote,bad;reflexivity.
     * destruct ih as[failed|[value[rest[suffix same]]]].
       -- left;intro x;cbn[app];rewrite key_cons,quote,bad,failed;reflexivity.
       -- right;exists(c::value),rest;split;[eapply suffix_trans;[exact suffix|apply suffix_cons]|].
          intro x;cbn[app];rewrite key_cons,quote,bad,same;reflexivity.
Qed.
Lemma value_cons:forall c rest,
 (match c::rest with 58::tail=>Some(Scan.dropWhile Scan.isWs tail)|_=>None end)=
 if c=?58 then Some(Scan.dropWhile Scan.isWs rest)else None.
Proof. intros c rest;do 58(destruct c as[|c];[reflexivity|]);destruct c;reflexivity. Qed.
Theorem value:forall l,
 (forall x,Scan.naiveValue(l++10::x)=None)\/
 exists rest,Suffix rest l/\forall x,Scan.naiveValue(l++10::x)=Some(rest++10::x).
Proof.
 intro l;pose proof(suffix_drop Scan.isWs l)as suffix.
 destruct(Scan.dropWhile Scan.isWs l)as[|c rest]eqn:dropped.
 - left;intro x;unfold Scan.naiveValue;rewrite drop_append by reflexivity;rewrite dropped;reflexivity.
 - destruct(c=?58)eqn:colon.
   + right;exists(Scan.dropWhile Scan.isWs rest);split.
     * eapply suffix_trans;[apply suffix_drop|eapply suffix_trans;[apply suffix_cons|exact suffix]].
     * intro x;unfold Scan.naiveValue;rewrite drop_append by reflexivity;rewrite dropped;cbn[app];rewrite value_cons,colon,drop_append by reflexivity;reflexivity.
   + left;intro x;unfold Scan.naiveValue;rewrite drop_append by reflexivity;rewrite dropped;cbn[app];rewrite value_cons,colon;reflexivity.
Qed.
End ScanScalarLocal.
Print Assumptions ScanScalarLocal.natural.
Print Assumptions ScanScalarLocal.boolean.
Print Assumptions ScanScalarLocal.key.
Print Assumptions ScanScalarLocal.value.
