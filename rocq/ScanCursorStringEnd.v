(** Direct fast string-terminator scanning, including escaped bytes,
    raw control-byte failure, and the exact raw body and final suffix. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ScanCursorStringEnd.
Fixpoint closeFuel(fuel:nat)(b:Bytes)(j:nat):nat:=
  match fuel with
  |0=>0
  |S fuel=>if j<?length b then
    let c:=ScanCursor.byteAt b j in
    if c=?34 then j else if c=?92 then
      if S j<?length b then if ScanCursor.byteAt b(S j)<?32 then 0
        else closeFuel fuel b(S(S j))else 0
      else if c<?32 then 0 else closeFuel fuel b(S j)
    else 0
  end.
Definition strClose(b:Bytes)(j:nat):nat:=closeFuel(length b-j)b j.
Lemma body_step:forall c rest,Scan.naiveStrBody(c::rest)=
  if c=?34 then Some([],rest)else if c=?92 then
    match rest with
    |[]=>None
    |d::tail=>if d<?32 then None else
      match Scan.naiveStrBody tail with Some(body,last)=>Some(92::d::body,last)|None=>None end
    end
  else if c<?32 then None else
    match Scan.naiveStrBody rest with Some(body,last)=>Some(c::body,last)|None=>None end.
Proof.
  intros c rest;do 93 (destruct c as[|c];[destruct rest;reflexivity|]);reflexivity.
Qed.
Lemma closeFuel_bound:forall fuel b j,closeFuel fuel b j=0\/
  (j<=closeFuel fuel b j/\closeFuel fuel b j<length b/\ScanCursor.byteAt b(closeFuel fuel b j)=34).
Proof.
  induction fuel as[|fuel ih];intros b j;[left;reflexivity|].
  cbn[closeFuel];destruct(j<?length b)eqn:jb;[|left;reflexivity].
  destruct(ScanCursor.byteAt b j=?34)eqn:quote.
  - right;apply Nat.ltb_lt in jb;apply Nat.eqb_eq in quote;auto.
  - destruct(ScanCursor.byteAt b j=?92).
    + destruct(S j<?length b);[|left;reflexivity].
      destruct(ScanCursor.byteAt b(S j)<?32);[left;reflexivity|].
      specialize(ih b(S(S j)));destruct ih as[zero|[lo[hi value]]];[left;exact zero|right;repeat split;try assumption;lia].
    + destruct(ScanCursor.byteAt b j<?32);[left;reflexivity|].
      specialize(ih b(S j));destruct ih as[zero|[lo[hi value]]];[left;exact zero|right;repeat split;try assumption;lia].
Qed.
Lemma closeFuel_exact:forall fuel b j,0<j->length b-j<=fuel->
  Scan.naiveStrBody(skipn j b)=
    let e:=closeFuel fuel b j in
    if e=?0 then None else Some(firstn(e-j)(skipn j b),skipn(S e)b).
Proof.
  induction fuel as[|fuel ih];intros b j positive enough.
  - cbn[closeFuel];rewrite ScanCursor.suffix_end by lia;reflexivity.
  - cbn[closeFuel];destruct(j<?length b)eqn:jb.
    + apply Nat.ltb_lt in jb;rewrite(ScanCursor.suffix_cons b j jb),body_step.
      destruct(ScanCursor.byteAt b j=?34)eqn:quote.
      * assert(nonzero:(j=?0)=false)by(apply Nat.eqb_neq;lia).
        rewrite nonzero,Nat.sub_diag;reflexivity.
      * destruct(ScanCursor.byteAt b j=?92)eqn:slash.
        -- destruct(S j<?length b)eqn:next.
           ++ apply Nat.ltb_lt in next;rewrite(ScanCursor.suffix_cons b(S j)next).
              destruct(ScanCursor.byteAt b(S j)<?32)eqn:control;[reflexivity|].
              rewrite(ih b(S(S j))ltac:(lia)ltac:(lia)).
              remember(closeFuel fuel b(S(S j)))as e eqn:result;cbn zeta;destruct(e=?0)eqn:zero;[reflexivity|].
              pose proof(closeFuel_bound fuel b(S(S j)))as bound;rewrite <-result in bound.
              apply Nat.eqb_neq in zero;destruct bound as[impossible|[lo more]];[contradiction|].
              apply Nat.eqb_eq in slash;rewrite slash.
              replace(e-j)with(S(S(e-S(S j))))by lia;reflexivity.
           ++ apply Nat.ltb_ge in next;rewrite(ScanCursor.suffix_end b(S j)next);reflexivity.
        -- destruct(ScanCursor.byteAt b j<?32)eqn:control;[reflexivity|].
           rewrite(ih b(S j)ltac:(lia)ltac:(lia)).
           remember(closeFuel fuel b(S j))as e eqn:result;cbn zeta;destruct(e=?0)eqn:zero;[reflexivity|].
           pose proof(closeFuel_bound fuel b(S j))as bound;rewrite <-result in bound.
           apply Nat.eqb_neq in zero;destruct bound as[impossible|[lo more]];[contradiction|].
           replace(e-j)with(S(e-S j))by lia;reflexivity.
    + apply Nat.ltb_ge in jb;rewrite(ScanCursor.suffix_end b j jb);reflexivity.
Qed.
Theorem strClose_exact:forall b j,0<j->Scan.naiveStrBody(skipn j b)=
  let e:=strClose b j in if e=?0 then None else Some(firstn(e-j)(skipn j b),skipn(S e)b).
Proof. intros;apply closeFuel_exact;lia. Qed.
Theorem strClose_failure:forall b j,0<j->(strClose b j=0<->Scan.naiveStrBody(skipn j b)=None).
Proof.
  intros b j positive;rewrite(strClose_exact b j positive);cbn zeta;destruct(strClose b j=?0)eqn:e.
  - apply Nat.eqb_eq in e;split;auto.
  - apply Nat.eqb_neq in e;split;congruence.
Qed.
Theorem strClose_bounds:forall b j,strClose b j<>0->j<=strClose b j/\strClose b j<length b.
Proof. intros b j nonzero;destruct(closeFuel_bound(length b-j)b j)as[zero|[lo[hi quote]]];[contradiction|auto]. Qed.
End ScanCursorStringEnd.
Print Assumptions ScanCursorStringEnd.strClose_exact.
Print Assumptions ScanCursorStringEnd.strClose_failure.
