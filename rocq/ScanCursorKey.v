(** The indexed key terminator from Fast.lean has the same malformed-key
    behavior and exact key/rest bytes as Naive.lean's list recognizer. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ScanCursorKey.
Fixpoint keyEndFuel(fuel:nat)(b:Bytes)(j:nat):nat:=
  match fuel with
  |0=>0
  |S fuel=>if j<?length b then
    let c:=ScanCursor.byteAt b j in
    if c=?34 then j else if (c<?32)||(c=?92)then 0 else keyEndFuel fuel b(S j)
    else 0
  end.
Definition keyEnd(b:Bytes)(j:nat):nat:=keyEndFuel(length b-j)b j.
Lemma keyEndFuel_bound:forall fuel b j,keyEndFuel fuel b j=0\/
  (j<=keyEndFuel fuel b j/\keyEndFuel fuel b j<length b/\ScanCursor.byteAt b(keyEndFuel fuel b j)=34).
Proof.
  induction fuel as[|fuel ih];intros b j;[left;reflexivity|].
  cbn[keyEndFuel];destruct(j<?length b)eqn:jb;[|left;reflexivity].
  destruct(ScanCursor.byteAt b j=?34)eqn:quote.
  - right;apply Nat.ltb_lt in jb;apply Nat.eqb_eq in quote;auto.
  - destruct((ScanCursor.byteAt b j<?32)||(ScanCursor.byteAt b j=?92));[left;reflexivity|].
    specialize(ih b(S j));destruct ih as[zero|[lo[hi value]]];[left;exact zero|right;repeat split;try assumption;lia].
Qed.
Lemma keyEndFuel_exact:forall fuel b j,0<j->length b-j<=fuel->
  Scan.naiveKeyBody(skipn j b)=
    let e:=keyEndFuel fuel b j in
    if e=?0 then None else Some(firstn(e-j)(skipn j b),skipn(S e)b).
Proof.
  induction fuel as[|fuel ih];intros b j positive enough.
  - cbn[keyEndFuel];rewrite ScanCursor.suffix_end by lia;reflexivity.
  - cbn[keyEndFuel];destruct(j<?length b)eqn:jb.
    + apply Nat.ltb_lt in jb;rewrite(ScanCursor.suffix_cons b j jb).
      remember(ScanCursor.byteAt b j)as c eqn:byte.
      destruct(c=?34)eqn:quote.
      * apply Nat.eqb_eq in quote;rewrite quote;cbn[Scan.naiveKeyBody].
        assert(jzero:(j=?0)=false)by(apply Nat.eqb_neq;lia).
        rewrite jzero,Nat.sub_diag;reflexivity.
      * assert(body:Scan.naiveKeyBody(c::skipn(S j)b)=
          if(c<?32)||(c=?92)then None else
          match Scan.naiveKeyBody(skipn(S j)b)with
          |Some(key,rest)=>Some(c::key,rest)|None=>None end).
        { apply Nat.eqb_neq in quote.
          do 34 (destruct c as[|c];[reflexivity|]).
          destruct c as[|c];[contradiction|reflexivity]. }
        rewrite body;destruct((c<?32)||(c=?92))eqn:bad;[reflexivity|].
        rewrite(ih b(S j)ltac:(lia)ltac:(lia)).
        remember(keyEndFuel fuel b(S j))as e eqn:result;cbn zeta;destruct(e=?0)eqn:zero;[reflexivity|].
        pose proof(keyEndFuel_bound fuel b(S j))as bound;rewrite <-result in bound.
        apply Nat.eqb_neq in zero;destruct bound as[impossible|[lo more]];[contradiction|].
        replace(e-j)with(S(e-S j))by lia;reflexivity.
    + apply Nat.ltb_ge in jb;rewrite(ScanCursor.suffix_end b j jb);reflexivity.
Qed.
Theorem keyEnd_exact:forall b j,0<j->Scan.naiveKeyBody(skipn j b)=
  let e:=keyEnd b j in if e=?0 then None else Some(firstn(e-j)(skipn j b),skipn(S e)b).
Proof. intros;apply keyEndFuel_exact;lia. Qed.
Theorem keyEnd_failure:forall b j,0<j->(keyEnd b j=0<->Scan.naiveKeyBody(skipn j b)=None).
Proof.
  intros b j positive;rewrite(keyEnd_exact b j positive);cbn zeta;destruct(keyEnd b j=?0)eqn:e.
  - apply Nat.eqb_eq in e;split;auto.
  - apply Nat.eqb_neq in e;split;congruence.
Qed.
Theorem keyEnd_bounds:forall b j,keyEnd b j<>0->j<=keyEnd b j/\keyEnd b j<length b.
Proof. intros b j nonzero;destruct(keyEndFuel_bound(length b-j)b j)as[zero|[lo[hi quote]]];[contradiction|auto]. Qed.
End ScanCursorKey.
Print Assumptions ScanCursorKey.keyEnd_exact.
Print Assumptions ScanCursorKey.keyEnd_failure.
