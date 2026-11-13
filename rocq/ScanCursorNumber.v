(** Exact indexed JSON-number boundaries, including leading-zero rejection.
    Decimal accumulation here is the source unbounded Nat loop; the fast
    readNat64 short-number optimization is a separate refinement. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ScanCursorNumber.
Definition numEnd(b:Bytes)(i:nat):nat:=
  let e:=ScanCursor.skipDigits b i in
  if e=?i then i else if(ScanCursor.byteAt b i=?48)&&negb(e=?i+1)then i else e.
Definition number(b:Bytes)(i:nat):option(nat*nat):=
  let e:=numEnd b i in if e=?i then None else Some(ScanCursor.readNat b i 0,e).
Lemma take_head:forall (p:nat->bool)(input:Bytes) c rest,Scan.takeWhile p input=c::rest->exists tail,input=c::tail.
Proof.
  intros p input c rest run;destruct input as[|x input];[discriminate|].
  cbn[Scan.takeWhile]in run;destruct(p x);[inversion run;subst;exists input;reflexivity|discriminate].
Qed.
Lemma naive_number_nonempty:forall input c ds,Scan.takeWhile Scan.isDigit input=c::ds->
  Scan.naiveNum input=if(c=?48)&&negb(length ds=?0)then None
    else Some(Scan.digitsVal(c::ds),Scan.dropWhile Scan.isDigit input).
Proof.
  intros input c ds digits;unfold Scan.naiveNum;rewrite digits.
  do 48 (destruct c as[|c];[destruct ds;reflexivity|]).
  destruct c as[|c];destruct ds;reflexivity.
Qed.
Theorem number_refines:forall b i,
  option_map(fun '(value,next)=>(value,skipn next b))(number b i)=Scan.naiveNum(skipn i b).
Proof.
  intros b i.
  pose proof(ScanCursor.skip_index Scan.isDigit b i)as boundary.
  remember(Scan.takeWhile Scan.isDigit(skipn i b))as ds eqn:digits.
  unfold number,numEnd,ScanCursor.skipDigits;rewrite boundary.
  destruct ds as[|c ds].
  - cbn[length];rewrite Nat.add_0_r,Nat.eqb_refl;cbn zeta;rewrite Nat.eqb_refl;cbn[option_map].
    unfold Scan.naiveNum;rewrite <-digits;reflexivity.
  - destruct(take_head Scan.isDigit(skipn i b)c ds(eq_sym digits))as[tail suffix].
    pose proof(proj1(ScanCursor.suffix_head b i c tail suffix))as head.
    rewrite head;cbn[length];cbn[length]in boundary.
    assert(nonempty:(i+S(length ds)=?i)=false)by(apply Nat.eqb_neq;lia).
    rewrite nonempty.
    rewrite(naive_number_nonempty(skipn i b)c ds(eq_sym digits)).
    rewrite ScanCursor.readNat_zero,<-digits.
    assert(rest:skipn(i+S(length ds))b=Scan.dropWhile Scan.isDigit(skipn i b)).
    { rewrite <-boundary;apply ScanCursor.skip_suffix. }
    destruct ds as[|d ds].
    + cbn[length]in *;rewrite !Nat.eqb_refl;cbn[negb];rewrite !andb_false_r.
      cbn zeta;rewrite nonempty;cbn[option_map];rewrite rest;reflexivity.
    + cbn[length]in *.
      assert(many:(i+S(S(length ds))=?i+1)=false)by(apply Nat.eqb_neq;lia).
      rewrite many;cbn[Nat.eqb negb];rewrite !andb_true_r.
      destruct(c=?48);cbn zeta;[rewrite Nat.eqb_refl;reflexivity|].
      rewrite nonempty;cbn[option_map];rewrite rest;reflexivity.
Qed.
End ScanCursorNumber.
Print Assumptions ScanCursorNumber.number_refines.
