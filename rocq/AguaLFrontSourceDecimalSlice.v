(** Physical decimal intervals denote exactly the source scanner's Nat
    digit fold; byte conversion and every slice length are derived here. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontDecimalReadValue Scan ScanCursor.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontDecimalReadValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceDecimalSlice.
Lemma digit_fold_start ds acc :
 fold_left(fun a d=>(a*10+(d-48))%nat)ds acc=(acc*10^List.length ds+Scan.digitsVal ds)%nat.
Proof.
 revert acc;induction ds as[|d ds IH];intro acc.
 - cbn[fold_left Scan.digitsVal List.length Nat.pow];lia.
 - cbn[fold_left List.length];rewrite IH.
   unfold Scan.digitsVal at 2;cbn[fold_left];rewrite IH.
   rewrite Nat.pow_succ_r by lia;nia.
Qed.
Lemma digits_cons d ds : Scan.digitsVal(d::ds)=((d-48)*10^List.length ds+Scan.digitsVal ds)%nat.
Proof. unfold Scan.digitsVal at 1;cbn[fold_left];apply digit_fold_start. Qed.
Local Opaque U W UB B word byte.
Theorem decimal_source_slice m start count :
 (start+count<=List.length(bytes m 243))%nat ->
 (forall j,(start<=j<start+count)%nat -> 48<=UB(nth j(bytes m 243)(B 0))<=57) ->
 decimalValue(bytes m 243)start count=
 Z.of_nat(Scan.digitsVal(firstn count(skipn start(frontInput m)))).
Proof.
 revert start;induction count as[|count IH];intros start Bound Digits;[reflexivity|].
 assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 assert(Inside:(start<List.length(frontInput m))%nat)by lia.
 rewrite(ScanCursor.suffix_cons(frontInput m)start Inside);cbn[firstn];rewrite digits_cons.
 cbn[decimalValue];rewrite IH by(first[lia|intros j Range;apply Digits;lia]).
 assert(TailLength:List.length(firstn count(skipn(Datatypes.S start)(frontInput m)))=count).
 { rewrite length_firstn,length_skipn,Nat.min_l;lia. }
 rewrite Nat2Z.inj_add,Nat2Z.inj_mul,TailLength,Nat2Z.inj_pow.
 assert(Head:Z.of_nat(ScanCursor.byteAt(frontInput m)start)=UB(nth start(bytes m 243)(B 0))).
 { unfold ScanCursor.byteAt;rewrite front_input_nth,getD_natural;reflexivity. }
 rewrite Nat2Z.inj_sub by(specialize(Digits start ltac:(lia));lia);rewrite Head;reflexivity.
Qed.
Theorem source_slice_digits m start count :
 (start+count<=List.length(bytes m 243))%nat ->
 (forall j,(start<=j<start+count)%nat -> 48<=UB(nth j(bytes m 243)(B 0))<=57) ->
 Forall(fun d=>Scan.isDigit d=true)(firstn count(skipn start(frontInput m))).
Proof.
 revert start;induction count as[|count IH];intros start Bound Digits;[constructor|].
 assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 rewrite(ScanCursor.suffix_cons(frontInput m)start ltac:(lia));cbn[firstn];constructor.
 - assert(Head:Z.of_nat(ScanCursor.byteAt(frontInput m)start)=UB(nth start(bytes m 243)(B 0))).
   { unfold ScanCursor.byteAt;rewrite front_input_nth,getD_natural;reflexivity. }
   specialize(Digits start ltac:(lia));unfold Scan.isDigit;apply andb_true_iff;split;apply Nat.leb_le;lia.
 - apply IH;[lia|intros j Range;apply Digits;lia].
Qed.
Print Assumptions decimal_source_slice.
End AguaLFrontSourceDecimalSlice.
