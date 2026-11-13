(** The actual bounded UInt64 digit loop and the 18-digit optimization
    refine the unbounded source reader, including JSON number boundaries. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorNumber ScanDecimalWord.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ScanCursorWord.
Fixpoint readFuel(fuel:nat)(b:Bytes)(i e:nat)(acc:Z):Z:=
  match fuel with
  |0=>acc
  |S fuel=>if i<?length b then if i<?e then
      readFuel fuel b(S i)e(ScanDecimalWord.step acc(ScanCursor.byteAt b i))else acc else acc
  end.
Definition readNat64(b:Bytes)(i e:nat)(acc:Z):Z:=readFuel(length b-i)b i e acc.
Definition readNatAt(b:Bytes)(i e:nat):nat:=
  if e-i<=?18 then Z.to_nat(readNat64 b i e 0%Z)else ScanCursor.readNat b i 0.
Lemma readFuel_slice:forall fuel b i e acc,length b-i<=fuel->readFuel fuel b i e acc=
  fold_left ScanDecimalWord.step(firstn(e-i)(skipn i b))acc.
Proof.
  induction fuel as[|fuel ih];intros b i e acc enough.
  - cbn[readFuel];rewrite ScanCursor.suffix_end by lia;rewrite firstn_nil;reflexivity.
  - cbn[readFuel];destruct(i<?length b)eqn:ib.
    + apply Nat.ltb_lt in ib;destruct(i<?e)eqn:ie.
      * apply Nat.ltb_lt in ie;rewrite(ScanCursor.suffix_cons b i ib).
        replace(e-i)with(S(e-S i))by lia;cbn[firstn fold_left];apply ih;lia.
      * apply Nat.ltb_ge in ie;replace(e-i)with 0 by lia;reflexivity.
    + apply Nat.ltb_ge in ib;rewrite(ScanCursor.suffix_end b i ib),firstn_nil;reflexivity.
Qed.
Theorem readNat64_slice:forall b i e acc,readNat64 b i e acc=
  fold_left ScanDecimalWord.step(firstn(e-i)(skipn i b))acc.
Proof. intros;apply readFuel_slice;lia. Qed.
Lemma take_prefix:forall p(input:Bytes),firstn(length(Scan.takeWhile p input))input=Scan.takeWhile p input.
Proof.
  intros p input;induction input as[|d input ih];[reflexivity|].
  cbn[Scan.takeWhile];destruct(p d);[cbn[length firstn];rewrite ih;reflexivity|reflexivity].
Qed.
Lemma take_valid:forall p(input:Bytes),Forall(fun d=>p d=true)(Scan.takeWhile p input).
Proof.
  intros p input;induction input as[|d input ih];[constructor|].
  cbn[Scan.takeWhile];destruct(p d)eqn:valid;[constructor;assumption|constructor].
Qed.
Theorem readNatAt_digits:forall b i,readNatAt b i(ScanCursor.skipDigits b i)=ScanCursor.readNat b i 0.
Proof.
  intros b i;unfold readNatAt;destruct(ScanCursor.skipDigits b i-i<=?18)eqn:short;[|reflexivity].
  apply Nat.leb_le in short;rewrite readNat64_slice.
  pose proof(ScanCursor.skip_index Scan.isDigit b i)as boundary.
  assert(count:ScanCursor.skipDigits b i-i=length(Scan.takeWhile Scan.isDigit(skipn i b))).
  { unfold ScanCursor.skipDigits;rewrite boundary;lia. }
  rewrite count,take_prefix,ScanDecimalWord.short_digits_to_nat.
  - symmetry;apply ScanCursor.readNat_zero.
  - apply take_valid.
  - rewrite <-count;exact short.
Qed.
Definition number(b:Bytes)(i:nat):option(nat*nat):=
  let e:=ScanCursorNumber.numEnd b i in if e=?i then None else Some(readNatAt b i e,e).
Lemma numEnd_selected:forall b i,ScanCursorNumber.numEnd b i<>i->
  ScanCursorNumber.numEnd b i=ScanCursor.skipDigits b i.
Proof.
  intros b i;unfold ScanCursorNumber.numEnd.
  destruct(ScanCursor.skipDigits b i=?i);[congruence|].
  destruct((ScanCursor.byteAt b i=?48)&&negb(ScanCursor.skipDigits b i=?i+1));congruence.
Qed.
Theorem number_same:forall b i,number b i=ScanCursorNumber.number b i.
Proof.
  intros b i;unfold number,ScanCursorNumber.number.
  destruct(ScanCursorNumber.numEnd b i=?i)eqn:empty;[reflexivity|].
  apply Nat.eqb_neq in empty;rewrite(numEnd_selected b i empty),readNatAt_digits;reflexivity.
Qed.
Theorem number_refines:forall b i,
  option_map(fun '(value,next)=>(value,skipn next b))(number b i)=Scan.naiveNum(skipn i b).
Proof. intros;rewrite number_same;apply ScanCursorNumber.number_refines. Qed.
End ScanCursorWord.
Print Assumptions ScanCursorWord.readNatAt_digits.
Print Assumptions ScanCursorWord.number_refines.
