(** The fast scanner's at-most-18-digit path cannot overflow UInt64.
    Both the UInt8 subtraction and UInt64 multiply/add are represented
    with their actual modular arithmetic. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ScanDecimalWord.
Definition limit:Z:=(2^64)%Z.
Definition byteDigit(d:nat):Z:=Z.of_nat((d+256-48)mod 256).
Definition step(acc:Z)(d:nat):Z:=(((acc*10)mod limit+byteDigit d)mod limit)%Z.
Fixpoint capacity(n:nat):Z:=match n with 0=>1%Z|S n=>(10*capacity n)%Z end.
Lemma capacity_positive:forall n,(0<capacity n)%Z.
Proof. induction n;cbn[capacity];nia. Qed.
Lemma capacity_mono:forall n m,n<=m->(capacity n<=capacity m)%Z.
Proof.
  intros n m bound;induction bound;[lia|].
  pose proof(capacity_positive m);cbn[capacity];nia.
Qed.
Lemma capacity_small:forall n,n<=18->(capacity n<limit)%Z.
Proof.
  intros n bound;pose proof(capacity_mono n 18 bound).
  assert(small:(capacity 18<limit)%Z)by(vm_compute;reflexivity).
  lia.
Qed.
Lemma digit_range:forall d,Scan.isDigit d=true->48<=d/\d<=57.
Proof. intros d h;unfold Scan.isDigit in h;apply andb_true_iff in h as[lo hi];apply Nat.leb_le in lo,hi;auto. Qed.
Lemma byte_digit:forall d,Scan.isDigit d=true->byteDigit d=(Z.of_nat d-48)%Z.
Proof.
  intros d valid;destruct(digit_range d valid)as[lo hi];unfold byteDigit.
  assert(remainder:d-48=(d+256-48)mod 256).
  { apply Nat.mod_unique with(q:=1);lia. }
  rewrite <-remainder,Nat2Z.inj_sub by lia;reflexivity.
Qed.
Lemma exact_with_bound:forall ds k acc,Forall(fun d=>Scan.isDigit d=true)ds->
  k+length ds<=18->(Z.of_nat acc<capacity k)%Z->
  fold_left step ds(Z.of_nat acc)=Z.of_nat(fold_left(fun a d=>a*10+(d-48))ds acc).
Proof.
  induction ds as[|d ds ih];intros k acc valid size small;[reflexivity|].
  inversion valid as[|x xs hd rest];subst x xs;cbn[fold_left].
  destruct(digit_range d hd)as[dlo dhi].
  assert(next:Z.of_nat(acc*10+(d-48))=(Z.of_nat acc*10+(Z.of_nat d-48))%Z).
  { rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_sub by lia;reflexivity. }
  assert(nextbound:(Z.of_nat(acc*10+(d-48))<capacity(S k))%Z).
  { rewrite next;cbn[capacity];lia. }
  assert(nextsmall:(Z.of_nat(acc*10+(d-48))<limit)%Z).
  { pose proof(capacity_small(S k)ltac:(cbn[length]in size;lia));lia. }
  assert(value:step(Z.of_nat acc)d=Z.of_nat(acc*10+(d-48))).
  { unfold step;rewrite(byte_digit d hd).
    rewrite (Z.mod_small (Z.of_nat acc*10)%Z limit) by(rewrite next in nextsmall;lia).
    rewrite Z.mod_small by(rewrite next in nextsmall;lia).
    exact(eq_sym next). }
  rewrite value;apply(ih(S k));[exact rest|cbn[length]in size;lia|exact nextbound].
Qed.
Theorem short_digits_exact:forall ds,Forall(fun d=>Scan.isDigit d=true)ds->length ds<=18->
  fold_left step ds 0%Z=Z.of_nat(Scan.digitsVal ds).
Proof. intros ds valid size;exact(exact_with_bound ds 0 0 valid size ltac:(cbn;lia)). Qed.
Theorem short_digits_to_nat:forall ds,Forall(fun d=>Scan.isDigit d=true)ds->length ds<=18->
  Z.to_nat(fold_left step ds 0%Z)=Scan.digitsVal ds.
Proof. intros;rewrite(short_digits_exact ds H H0);apply Nat2Z.id. Qed.
End ScanDecimalWord.
Print Assumptions ScanDecimalWord.short_digits_exact.
Print Assumptions ScanDecimalWord.short_digits_to_nat.
