(** Gcd and shift results from the actual checked WF characteristic clauses.
    Their division/modulo dependencies use the already derived native laws. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Arith.Wf_nat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics CoreNative NatOperationChecks
  NatRecurrenceValues NatRecurrenceGround NatEquationInvariant NatWfChecks NatWfInvariant NatWfGroundContext NatWfDivMod.
Import ListNotations.
Unset Implicit Arguments.
Module NatWfGcdShift.
Import CoreNative NatOperationChecks NatWfChecks.
Section Arithmetic.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name->nat).
Let cv := em_cval m.
Let value := NatRecurrenceGround.value env cv phi.
Let number := NatRecurrenceGround.number cv phi.
Let enabled := NatRecurrenceGround.enabled env.
Let op1 := NatRecurrenceValues.op1 app value.
Let op2 := NatRecurrenceValues.op2 app value.
Hypothesis structural : NatEquationInvariant.Certified env cv.
Hypothesis wf : NatWfInvariant.Certified env cv.
Lemma gcd_step : enabled natGcdName -> forall a b, 0<a ->
  op2 natGcdName (number a) (number b)=op2 natGcdName (number (b mod a)) (number a).
Proof.
  intros he a b ha; pose proof (NatWfGroundContext.one env m phi wf natGcdName eq_refl he a b _ _ (or_introl eq_refl)) as h.
  change (op2 natBleName (op1 natSuccName (value natZeroName)) (number a)=value boolTrueName ->
    op2 natGcdName (number a) (number b)=op2 natGcdName (op2 natModName (number b) (number a)) (number a)) in h.
  pose proof (NatWfGroundContext.nat_supported env m phi wf natGcdName eq_refl he) as hn.
  pose proof (NatWfGroundContext.dependencies env m phi wf natGcdName eq_refl he natBleName (or_introl eq_refl)) as hble.
  pose proof (NatWfGroundContext.dependencies env m phi wf natGcdName eq_refl he natModName (or_intror (or_introl eq_refl))) as hm.
  unfold op1,op2,value,number,cv in h.
  rewrite (NatWfGroundContext.zero env m phi hn),(NatWfGroundContext.successor env m phi hn 0),
    (NatWfDivMod.modulo env m phi structural wf hm b a), (NatWfGroundContext.ble env m phi structural hble 1 a) in h.
  assert (hpos : (1<=?a)=true) by (apply Nat.leb_le; lia); rewrite hpos in h; exact (h eq_refl).
Qed.
Lemma gcd_zero : enabled natGcdName -> forall b, op2 natGcdName (number 0) (number b)=number b.
Proof.
  intros he b; pose proof (NatWfGroundContext.one env m phi wf natGcdName eq_refl he 0 b _ _ (or_intror (or_introl eq_refl))) as h.
  change (op2 natBleName (op1 natSuccName (value natZeroName)) (number 0)=value boolFalseName ->
    op2 natGcdName (number 0) (number b)=number b) in h.
  pose proof (NatWfGroundContext.nat_supported env m phi wf natGcdName eq_refl he) as hn.
  pose proof (NatWfGroundContext.dependencies env m phi wf natGcdName eq_refl he natBleName (or_introl eq_refl)) as hble.
  unfold op1,op2,value,number,cv in h.
  rewrite (NatWfGroundContext.zero env m phi hn),(NatWfGroundContext.successor env m phi hn 0),
    (NatWfGroundContext.ble env m phi structural hble 1 0) in h; exact (h eq_refl).
Qed.
Theorem gcd : enabled natGcdName -> forall a b, op2 natGcdName (number a) (number b)=number (Nat.gcd a b).
Proof.
  intros he a; induction a as [a ih] using lt_wf_ind; intro b; destruct a as [|a].
  - rewrite Nat.gcd_0_l; apply gcd_zero; exact he.
  - rewrite (gcd_step he (S a) b ltac:(lia)), (ih (b mod S a) (Nat.mod_upper_bound b (S a) ltac:(lia))), Nat.Lcm0.gcd_mod; reflexivity.
Qed.
Lemma shift_left_step : enabled natShiftLeftName -> forall a b,
  op2 natShiftLeftName (number a) (number (S b))=op2 natShiftLeftName (number (2*a)) (number b).
Proof.
  intros he a b; pose proof (NatWfGroundContext.one env m phi wf natShiftLeftName eq_refl he a (S b) _ _ (or_introl eq_refl)) as h.
  change (op2 natBleName (op1 natSuccName (value natZeroName)) (number (S b))=value boolTrueName ->
    op2 natShiftLeftName (number a) (number (S b))=
      op2 natShiftLeftName (op2 natMulName (op1 natSuccName (op1 natSuccName (value natZeroName))) (number a))
        (op2 natSubName (number (S b)) (op1 natSuccName (value natZeroName)))) in h.
  pose proof (NatWfGroundContext.nat_supported env m phi wf natShiftLeftName eq_refl he) as hn.
  pose proof (NatWfGroundContext.dependencies env m phi wf natShiftLeftName eq_refl he natBleName (or_intror (or_intror (or_introl eq_refl)))) as hble.
  pose proof (NatWfGroundContext.dependencies env m phi wf natShiftLeftName eq_refl he natSubName (or_introl eq_refl)) as hsub.
  pose proof (NatWfGroundContext.dependencies env m phi wf natShiftLeftName eq_refl he natMulName (or_intror (or_introl eq_refl))) as hmul.
  unfold op1,op2,value,number,cv in h.
  rewrite (NatWfGroundContext.zero env m phi hn),(NatWfGroundContext.successor env m phi hn 0),
    (NatWfGroundContext.successor env m phi hn 1), (NatWfGroundContext.mul env m phi structural hmul 2 a),
    (NatWfGroundContext.sub env m phi structural hsub (S b) 1), (NatWfGroundContext.ble env m phi structural hble 1 (S b)) in h.
  replace (S b-1) with b in h by lia; exact (h eq_refl).
Qed.
Lemma shift_left_zero : enabled natShiftLeftName -> forall a, op2 natShiftLeftName (number a) (number 0)=number a.
Proof.
  intros he a; pose proof (NatWfGroundContext.one env m phi wf natShiftLeftName eq_refl he a 0 _ _ (or_intror (or_introl eq_refl))) as h.
  change (op2 natBleName (op1 natSuccName (value natZeroName)) (number 0)=value boolFalseName ->
    op2 natShiftLeftName (number a) (number 0)=number a) in h.
  pose proof (NatWfGroundContext.nat_supported env m phi wf natShiftLeftName eq_refl he) as hn.
  pose proof (NatWfGroundContext.dependencies env m phi wf natShiftLeftName eq_refl he natBleName (or_intror (or_intror (or_introl eq_refl)))) as hble.
  unfold op1,op2,value,number,cv in h.
  rewrite (NatWfGroundContext.zero env m phi hn),(NatWfGroundContext.successor env m phi hn 0),
    (NatWfGroundContext.ble env m phi structural hble 1 0) in h; exact (h eq_refl).
Qed.
Theorem shift_left : enabled natShiftLeftName -> forall a b,
  op2 natShiftLeftName (number a) (number b)=number (Nat.shiftl a b).
Proof.
  intros he a b; revert a; induction b as [|b ih]; intro a.
  - rewrite Nat.shiftl_mul_pow2; cbn [Nat.pow]; rewrite Nat.mul_1_r; apply shift_left_zero; exact he.
  - rewrite (shift_left_step he a b), ih; f_equal; rewrite !Nat.shiftl_mul_pow2; cbn [Nat.pow]; nia.
Qed.
Lemma shift_right_step : enabled natShiftRightName -> forall a b,
  op2 natShiftRightName (number a) (number (S b))=
    op2 natDivName (op2 natShiftRightName (number a) (number b)) (number 2).
Proof.
  intros he a b; pose proof (NatWfGroundContext.one env m phi wf natShiftRightName eq_refl he a (S b) _ _ (or_introl eq_refl)) as h.
  change (op2 natBleName (op1 natSuccName (value natZeroName)) (number (S b))=value boolTrueName ->
    op2 natShiftRightName (number a) (number (S b))=
      op2 natDivName (op2 natShiftRightName (number a) (op2 natSubName (number (S b)) (op1 natSuccName (value natZeroName))))
        (op1 natSuccName (op1 natSuccName (value natZeroName)))) in h.
  pose proof (NatWfGroundContext.nat_supported env m phi wf natShiftRightName eq_refl he) as hn.
  pose proof (NatWfGroundContext.dependencies env m phi wf natShiftRightName eq_refl he natBleName (or_intror (or_introl eq_refl))) as hble.
  pose proof (NatWfGroundContext.dependencies env m phi wf natShiftRightName eq_refl he natSubName (or_introl eq_refl)) as hsub.
  unfold op1,op2,value,number,cv in h.
  rewrite (NatWfGroundContext.zero env m phi hn),(NatWfGroundContext.successor env m phi hn 0),
    (NatWfGroundContext.successor env m phi hn 1), (NatWfGroundContext.sub env m phi structural hsub (S b) 1),
    (NatWfGroundContext.ble env m phi structural hble 1 (S b)) in h.
  replace (S b-1) with b in h by lia; exact (h eq_refl).
Qed.
Lemma shift_right_zero : enabled natShiftRightName -> forall a, op2 natShiftRightName (number a) (number 0)=number a.
Proof.
  intros he a; pose proof (NatWfGroundContext.one env m phi wf natShiftRightName eq_refl he a 0 _ _ (or_intror (or_introl eq_refl))) as h.
  change (op2 natBleName (op1 natSuccName (value natZeroName)) (number 0)=value boolFalseName ->
    op2 natShiftRightName (number a) (number 0)=number a) in h.
  pose proof (NatWfGroundContext.nat_supported env m phi wf natShiftRightName eq_refl he) as hn.
  pose proof (NatWfGroundContext.dependencies env m phi wf natShiftRightName eq_refl he natBleName (or_intror (or_introl eq_refl))) as hble.
  unfold op1,op2,value,number,cv in h.
  rewrite (NatWfGroundContext.zero env m phi hn),(NatWfGroundContext.successor env m phi hn 0),
    (NatWfGroundContext.ble env m phi structural hble 1 0) in h; exact (h eq_refl).
Qed.
Theorem shift_right : enabled natShiftRightName -> forall a b,
  op2 natShiftRightName (number a) (number b)=number (Nat.shiftr a b).
Proof.
  intros he a b; induction b as [|b ih].
  - rewrite Nat.shiftr_div_pow2; cbn [Nat.pow]; rewrite Nat.div_1_r; apply shift_right_zero; exact he.
  - rewrite (shift_right_step he a b),ih.
    pose proof (NatWfGroundContext.dependencies env m phi wf natShiftRightName eq_refl he natDivName (or_intror (or_intror (or_introl eq_refl)))) as hd.
    transitivity (number (Nat.shiftr a b/2)); [exact (NatWfDivMod.division env m phi structural wf hd _ _)|].
    f_equal; rewrite !Nat.shiftr_div_pow2, Nat.Div0.div_div; cbn [Nat.pow]; rewrite Nat.mul_comm; reflexivity.
Qed.
End Arithmetic.
End NatWfGcdShift.
Print Assumptions NatWfGcdShift.gcd.
Print Assumptions NatWfGcdShift.shift_left.
Print Assumptions NatWfGcdShift.shift_right.
