(** Indexed scalar scanner loops from Frontend/Scan/Fast.lean.
    The cursor is a natural-number view of an in-bounds machine index.
    The length-derived fuel is internal and its result is proved equal
    to the list-byte scanner, including the exact unconsumed suffix. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Compare_dec Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ScanCursor.
Definition byteAt(b:Bytes)(i:nat):nat:=nth i b 0.
Lemma suffix_cons:forall b i,i<length b->skipn i b=byteAt b i::skipn(S i)b.
Proof.
  induction b as[|x b ih];intros[|i]bound;cbn in bound;try lia.
  - reflexivity.
  - cbn[skipn byteAt nth];apply ih;lia.
Qed.
Lemma suffix_end:forall (b:Bytes) i,length b<=i->skipn i b=[].
Proof. intros;apply skipn_all2;assumption. Qed.
Lemma suffix_head:forall b i c rest,skipn i b=c::rest->byteAt b i=c/\skipn(S i)b=rest.
Proof.
  intros b i c rest suffix;destruct(lt_dec i(length b))as[inside|outside].
  - rewrite(suffix_cons b i inside)in suffix;inversion suffix;auto.
  - rewrite suffix_end in suffix by lia;discriminate.
Qed.
Lemma take_drop_length:forall p(b:Bytes),
  length(Scan.takeWhile p b)+length(Scan.dropWhile p b)=length b.
Proof.
  intros p b;induction b as[|c b ih];[reflexivity|].
  cbn[Scan.takeWhile Scan.dropWhile];destruct(p c);cbn[length];lia.
Qed.
Fixpoint skipFuel(fuel:nat)(p:nat->bool)(b:Bytes)(i:nat):nat:=
  match fuel with
  |0=>i
  |S fuel=>if i<?length b then if p(byteAt b i)then skipFuel fuel p b(S i)else i else i
  end.
Definition skip(p:nat->bool)(b:Bytes)(i:nat):nat:=skipFuel(length b-i)p b i.
Definition skipWs:=skip Scan.isWs.
Definition skipDigits:=skip Scan.isDigit.
Lemma skipFuel_bounds:forall fuel p b i,i<=skipFuel fuel p b i/\skipFuel fuel p b i<=Nat.max i(length b).
Proof.
  induction fuel as[|fuel ih];intros p b i;cbn[skipFuel].
  - split;[lia|apply Nat.le_max_l].
  - destruct(i<?length b)eqn:bound;[|split;[lia|apply Nat.le_max_l]].
    destruct(p(byteAt b i));[|split;[lia|apply Nat.le_max_l]].
    specialize(ih p b(S i));apply Nat.ltb_lt in bound.
    rewrite Nat.max_r in ih by lia;rewrite Nat.max_r by lia;lia.
Qed.
Lemma skipFuel_suffix:forall fuel p b i,length b-i<=fuel->
  skipn(skipFuel fuel p b i)b=Scan.dropWhile p(skipn i b).
Proof.
  induction fuel as[|fuel ih];intros p b i enough.
  - cbn[skipFuel];rewrite suffix_end by lia;reflexivity.
  - cbn[skipFuel];destruct(i<?length b)eqn:bound.
    + apply Nat.ltb_lt in bound;rewrite(suffix_cons b i bound).
      cbn[Scan.dropWhile];destruct(p(byteAt b i));[apply ih;lia|exact(suffix_cons b i bound)].
    + apply Nat.ltb_ge in bound;rewrite suffix_end by lia;reflexivity.
Qed.
Theorem skip_suffix:forall p b i,skipn(skip p b i)b=Scan.dropWhile p(skipn i b).
Proof. intros;apply skipFuel_suffix;lia. Qed.
Theorem skip_bounds:forall p b i,i<=skip p b i/\skip p b i<=Nat.max i(length b).
Proof. intros;apply skipFuel_bounds. Qed.
Theorem skip_index:forall p b i,skip p b i=i+length(Scan.takeWhile p(skipn i b)).
Proof.
  intros p b i;destruct(skip_bounds p b i)as[lo hi].
  destruct(le_dec(length b)i)as[ended|inside].
  - rewrite Nat.max_l in hi by lia;rewrite suffix_end by lia;cbn;lia.
  - rewrite Nat.max_r in hi by lia.
    pose proof(f_equal(@length nat)(skip_suffix p b i))as remaining.
    pose proof(take_drop_length p(skipn i b))as parts.
    rewrite length_skipn in remaining,parts;lia.
Qed.
Lemma skipFuel_enough:forall fuel p b i,length b-i<=fuel->skipFuel fuel p b i=skip p b i.
Proof.
  intros fuel p b i enough.
  destruct(skipFuel_bounds fuel p b i)as[lo hi];destruct(skip_bounds p b i)as[lo' hi'].
  destruct(le_dec(length b)i)as[ended|inside].
  - rewrite Nat.max_l in hi,hi' by lia;lia.
  - rewrite Nat.max_r in hi,hi' by lia.
    pose proof(f_equal(@length nat)(skipFuel_suffix fuel p b i enough))as eq1.
    pose proof(f_equal(@length nat)(skip_suffix p b i))as eq2.
    rewrite length_skipn in eq1,eq2;lia.
Qed.
Theorem skip_equation:forall p b i,skip p b i=
  if i<?length b then if p(byteAt b i)then skip p b(S i)else i else i.
Proof.
  intros p b i;destruct(i<?length b)eqn:bound.
  - apply Nat.ltb_lt in bound;unfold skip at 1.
    replace(length b-i)with(S(length b-S i))by lia;cbn[skipFuel].
    assert(test:(i<?length b)=true)by(apply Nat.ltb_lt;lia).
    rewrite test;destruct(p(byteAt b i));reflexivity.
  - apply Nat.ltb_ge in bound;unfold skip;replace(length b-i)with 0 by lia;reflexivity.
Qed.
Fixpoint readNatFuel(fuel:nat)(b:Bytes)(i acc:nat):nat:=
  match fuel with
  |0=>acc
  |S fuel=>if i<?length b then
    let c:=byteAt b i in if Scan.isDigit c then readNatFuel fuel b(S i)(acc*10+(c-48))else acc
    else acc
  end.
Definition readNat(b:Bytes)(i acc:nat):nat:=readNatFuel(length b-i)b i acc.
Lemma readNatFuel_value:forall fuel b i acc,length b-i<=fuel->readNatFuel fuel b i acc=
  fold_left(fun a d=>a*10+(d-48))(Scan.takeWhile Scan.isDigit(skipn i b))acc.
Proof.
  induction fuel as[|fuel ih];intros b i acc enough.
  - cbn[readNatFuel];rewrite suffix_end by lia;reflexivity.
  - cbn[readNatFuel];destruct(i<?length b)eqn:bound.
    + apply Nat.ltb_lt in bound;rewrite(suffix_cons b i bound).
      cbn[Scan.takeWhile];destruct(Scan.isDigit(byteAt b i));[cbn[fold_left];apply ih;lia|reflexivity].
    + apply Nat.ltb_ge in bound;rewrite suffix_end by lia;reflexivity.
Qed.
Theorem readNat_value:forall b i acc,readNat b i acc=
  fold_left(fun a d=>a*10+(d-48))(Scan.takeWhile Scan.isDigit(skipn i b))acc.
Proof. intros;apply readNatFuel_value;lia. Qed.
Theorem readNat_zero:forall b i,readNat b i 0=Scan.digitsVal(Scan.takeWhile Scan.isDigit(skipn i b)).
Proof. intros;apply readNat_value. Qed.
Theorem readNat_equation:forall b i acc,readNat b i acc=
  if i<?length b then
    let c:=byteAt b i in if Scan.isDigit c then readNat b(S i)(acc*10+(c-48))else acc
  else acc.
Proof.
  intros b i acc;destruct(i<?length b)eqn:bound.
  - assert(inside:i<length b)by(apply Nat.ltb_lt;exact bound).
    unfold readNat at 1;replace(length b-i)with(S(length b-S i))by lia.
    cbn[readNatFuel];rewrite bound;destruct(Scan.isDigit(byteAt b i));reflexivity.
  - apply Nat.ltb_ge in bound;unfold readNat;replace(length b-i)with 0 by lia;reflexivity.
Qed.
End ScanCursor.
Print Assumptions ScanCursor.skip_equation.
Print Assumptions ScanCursor.skip_suffix.
Print Assumptions ScanCursor.readNat_value.
