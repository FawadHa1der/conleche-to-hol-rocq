(** The three actual bitwise WF operations are determined by their accepted
    clauses and the proved structural/division/modulo dependencies. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Arith.Wf_nat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics CoreNative NatOperationChecks
  NatRecurrenceValues NatRecurrenceGround NatEquationInvariant NatWfChecks NatWfInvariant NatWfGroundContext
  NatWfDivMod NatBitRecurrences.
Import ListNotations.
Unset Implicit Arguments.
Module NatWfBits.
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
Lemma land_step : enabled natLandName -> forall a b, 0<a ->
  op2 natLandName (number a) (number b)=
    op2 natAddName (op2 natMulName (number 2) (op2 natLandName (number (a/2)) (number (b/2))))
      (number ((a mod 2)*(b mod 2))).
Proof.
  intros he a b ha; pose proof (NatWfGroundContext.one env m phi wf natLandName eq_refl he a b _ _ (or_introl eq_refl)) as h.
  change (op2 natBleName (op1 natSuccName (value natZeroName)) (number a)=value boolTrueName ->
    op2 natLandName (number a) (number b)=
      op2 natAddName (op2 natMulName (op1 natSuccName (op1 natSuccName (value natZeroName)))
        (op2 natLandName (op2 natDivName (number a) (op1 natSuccName (op1 natSuccName (value natZeroName)))) (op2 natDivName (number b) (op1 natSuccName (op1 natSuccName (value natZeroName))))))
        (op2 natMulName (op2 natModName (number a) (op1 natSuccName (op1 natSuccName (value natZeroName)))) (op2 natModName (number b) (op1 natSuccName (op1 natSuccName (value natZeroName)))))) in h.
  pose proof (NatWfGroundContext.nat_supported env m phi wf natLandName eq_refl he) as hn.
  pose proof (NatWfGroundContext.dependencies env m phi wf natLandName eq_refl he natAddName ltac:(vm_compute; intuition)) as hadd.
  pose proof (NatWfGroundContext.dependencies env m phi wf natLandName eq_refl he natMulName ltac:(vm_compute; intuition)) as hmul.
  pose proof (NatWfGroundContext.dependencies env m phi wf natLandName eq_refl he natBleName ltac:(vm_compute; intuition)) as hble.
  pose proof (NatWfGroundContext.dependencies env m phi wf natLandName eq_refl he natDivName ltac:(vm_compute; intuition)) as hdiv.
  pose proof (NatWfGroundContext.dependencies env m phi wf natLandName eq_refl he natModName ltac:(vm_compute; intuition)) as hmod.
  unfold op1,op2,value,number,cv in h.
  rewrite (NatWfGroundContext.zero env m phi hn),(NatWfGroundContext.successor env m phi hn 0),
    (NatWfGroundContext.successor env m phi hn 1),
    (NatWfDivMod.division env m phi structural wf hdiv a 2), (NatWfDivMod.division env m phi structural wf hdiv b 2),
    (NatWfDivMod.modulo env m phi structural wf hmod a 2), (NatWfDivMod.modulo env m phi structural wf hmod b 2),
    (NatWfGroundContext.mul env m phi structural hmul (a mod 2) (b mod 2)),
    (NatWfGroundContext.ble env m phi structural hble 1 a) in h.
  assert (hpos : (1<=?a)=true) by (apply Nat.leb_le; lia); rewrite hpos in h; exact (h eq_refl).
Qed.
Lemma land_zero : enabled natLandName -> forall b, op2 natLandName (number 0) (number b)=number 0.
Proof.
  intros he b; pose proof (NatWfGroundContext.one env m phi wf natLandName eq_refl he 0 b _ _ (or_intror (or_introl eq_refl))) as h.
  change (op2 natBleName (op1 natSuccName (value natZeroName)) (number 0)=value boolFalseName ->
    op2 natLandName (number 0) (number b)=value natZeroName) in h.
  pose proof (NatWfGroundContext.nat_supported env m phi wf natLandName eq_refl he) as hn.
  pose proof (NatWfGroundContext.dependencies env m phi wf natLandName eq_refl he natBleName ltac:(vm_compute; intuition)) as hble.
  unfold op1,op2,value,number,cv in h.
  rewrite (NatWfGroundContext.zero env m phi hn),(NatWfGroundContext.successor env m phi hn 0),
    (NatWfGroundContext.ble env m phi structural hble 1 0) in h; exact (h eq_refl).
Qed.
Theorem land : enabled natLandName -> forall a b, op2 natLandName (number a) (number b)=number (Nat.land a b).
Proof.
  intros he a; induction a as [a ih] using lt_wf_ind; intro b; destruct a as [|a].
  - rewrite Nat.land_0_l; apply land_zero; exact he.
  - rewrite (land_step he (S a) b ltac:(lia)), (ih (S a/2) (Nat.div_lt (S a) 2 ltac:(lia) ltac:(lia))).
    pose proof (NatWfGroundContext.dependencies env m phi wf natLandName eq_refl he natMulName ltac:(vm_compute; intuition)) as hmul.
    pose proof (NatWfGroundContext.dependencies env m phi wf natLandName eq_refl he natAddName ltac:(vm_compute; intuition)) as hadd.
    unfold op2,value,number,cv.
    rewrite (NatWfGroundContext.mul env m phi structural hmul 2 (Nat.land (S a/2) (b/2))),
      (NatWfGroundContext.add env m phi structural hadd).
    f_equal; symmetry; apply NatBitRecurrences.land.
Qed.
Lemma lor_step : enabled natLorName -> forall a b, 0<a ->
  op2 natLorName (number a) (number b)=
    op2 natAddName (op2 natMulName (number 2) (op2 natLorName (number (a/2)) (number (b/2))))
      (number (a mod 2+b mod 2-(a mod 2)*(b mod 2))).
Proof.
  intros he a b ha; pose proof (NatWfGroundContext.one env m phi wf natLorName eq_refl he a b _ _ (or_introl eq_refl)) as h.
  change (op2 natBleName (op1 natSuccName (value natZeroName)) (number a)=value boolTrueName ->
    op2 natLorName (number a) (number b)=
      op2 natAddName (op2 natMulName (op1 natSuccName (op1 natSuccName (value natZeroName)))
        (op2 natLorName (op2 natDivName (number a) (op1 natSuccName (op1 natSuccName (value natZeroName)))) (op2 natDivName (number b) (op1 natSuccName (op1 natSuccName (value natZeroName))))))
        (op2 natSubName (op2 natAddName (op2 natModName (number a) (op1 natSuccName (op1 natSuccName (value natZeroName)))) (op2 natModName (number b) (op1 natSuccName (op1 natSuccName (value natZeroName))))) (op2 natMulName (op2 natModName (number a) (op1 natSuccName (op1 natSuccName (value natZeroName)))) (op2 natModName (number b) (op1 natSuccName (op1 natSuccName (value natZeroName))))))) in h.
  pose proof (NatWfGroundContext.nat_supported env m phi wf natLorName eq_refl he) as hn.
  pose proof (NatWfGroundContext.dependencies env m phi wf natLorName eq_refl he natAddName ltac:(vm_compute; intuition)) as hadd.
  pose proof (NatWfGroundContext.dependencies env m phi wf natLorName eq_refl he natMulName ltac:(vm_compute; intuition)) as hmul.
  pose proof (NatWfGroundContext.dependencies env m phi wf natLorName eq_refl he natBleName ltac:(vm_compute; intuition)) as hble.
  pose proof (NatWfGroundContext.dependencies env m phi wf natLorName eq_refl he natDivName ltac:(vm_compute; intuition)) as hdiv.
  pose proof (NatWfGroundContext.dependencies env m phi wf natLorName eq_refl he natModName ltac:(vm_compute; intuition)) as hmod.
  pose proof (NatWfGroundContext.dependencies env m phi wf natLorName eq_refl he natSubName ltac:(vm_compute; intuition)) as hsub.
  unfold op1,op2,value,number,cv in h.
  rewrite (NatWfGroundContext.zero env m phi hn),(NatWfGroundContext.successor env m phi hn 0),
    (NatWfGroundContext.successor env m phi hn 1),
    (NatWfDivMod.division env m phi structural wf hdiv a 2), (NatWfDivMod.division env m phi structural wf hdiv b 2),
    (NatWfDivMod.modulo env m phi structural wf hmod a 2), (NatWfDivMod.modulo env m phi structural wf hmod b 2),
    (NatWfGroundContext.add env m phi structural hadd (a mod 2) (b mod 2)), (NatWfGroundContext.mul env m phi structural hmul (a mod 2) (b mod 2)), (NatWfGroundContext.sub env m phi structural hsub (a mod 2+b mod 2) ((a mod 2)*(b mod 2))),
    (NatWfGroundContext.ble env m phi structural hble 1 a) in h.
  assert (hpos : (1<=?a)=true) by (apply Nat.leb_le; lia); rewrite hpos in h; exact (h eq_refl).
Qed.
Lemma lor_zero : enabled natLorName -> forall b, op2 natLorName (number 0) (number b)=number b.
Proof.
  intros he b; pose proof (NatWfGroundContext.one env m phi wf natLorName eq_refl he 0 b _ _ (or_intror (or_introl eq_refl))) as h.
  change (op2 natBleName (op1 natSuccName (value natZeroName)) (number 0)=value boolFalseName ->
    op2 natLorName (number 0) (number b)=number b) in h.
  pose proof (NatWfGroundContext.nat_supported env m phi wf natLorName eq_refl he) as hn.
  pose proof (NatWfGroundContext.dependencies env m phi wf natLorName eq_refl he natBleName ltac:(vm_compute; intuition)) as hble.
  unfold op1,op2,value,number,cv in h.
  rewrite (NatWfGroundContext.zero env m phi hn),(NatWfGroundContext.successor env m phi hn 0),
    (NatWfGroundContext.ble env m phi structural hble 1 0) in h; exact (h eq_refl).
Qed.
Theorem lor : enabled natLorName -> forall a b, op2 natLorName (number a) (number b)=number (Nat.lor a b).
Proof.
  intros he a; induction a as [a ih] using lt_wf_ind; intro b; destruct a as [|a].
  - rewrite Nat.lor_0_l; apply lor_zero; exact he.
  - rewrite (lor_step he (S a) b ltac:(lia)), (ih (S a/2) (Nat.div_lt (S a) 2 ltac:(lia) ltac:(lia))).
    pose proof (NatWfGroundContext.dependencies env m phi wf natLorName eq_refl he natMulName ltac:(vm_compute; intuition)) as hmul.
    pose proof (NatWfGroundContext.dependencies env m phi wf natLorName eq_refl he natAddName ltac:(vm_compute; intuition)) as hadd.
    unfold op2,value,number,cv.
    rewrite (NatWfGroundContext.mul env m phi structural hmul 2 (Nat.lor (S a/2) (b/2))),
      (NatWfGroundContext.add env m phi structural hadd).
    f_equal; symmetry; apply NatBitRecurrences.lor.
Qed.
Lemma xor_step : enabled natXorName -> forall a b, 0<a ->
  op2 natXorName (number a) (number b)=
    op2 natAddName (op2 natMulName (number 2) (op2 natXorName (number (a/2)) (number (b/2))))
      (number ((a mod 2+b mod 2) mod 2)).
Proof.
  intros he a b ha; pose proof (NatWfGroundContext.one env m phi wf natXorName eq_refl he a b _ _ (or_introl eq_refl)) as h.
  change (op2 natBleName (op1 natSuccName (value natZeroName)) (number a)=value boolTrueName ->
    op2 natXorName (number a) (number b)=
      op2 natAddName (op2 natMulName (op1 natSuccName (op1 natSuccName (value natZeroName)))
        (op2 natXorName (op2 natDivName (number a) (op1 natSuccName (op1 natSuccName (value natZeroName)))) (op2 natDivName (number b) (op1 natSuccName (op1 natSuccName (value natZeroName))))))
        (op2 natModName (op2 natAddName (op2 natModName (number a) (op1 natSuccName (op1 natSuccName (value natZeroName)))) (op2 natModName (number b) (op1 natSuccName (op1 natSuccName (value natZeroName))))) (op1 natSuccName (op1 natSuccName (value natZeroName))))) in h.
  pose proof (NatWfGroundContext.nat_supported env m phi wf natXorName eq_refl he) as hn.
  pose proof (NatWfGroundContext.dependencies env m phi wf natXorName eq_refl he natAddName ltac:(vm_compute; intuition)) as hadd.
  pose proof (NatWfGroundContext.dependencies env m phi wf natXorName eq_refl he natMulName ltac:(vm_compute; intuition)) as hmul.
  pose proof (NatWfGroundContext.dependencies env m phi wf natXorName eq_refl he natBleName ltac:(vm_compute; intuition)) as hble.
  pose proof (NatWfGroundContext.dependencies env m phi wf natXorName eq_refl he natDivName ltac:(vm_compute; intuition)) as hdiv.
  pose proof (NatWfGroundContext.dependencies env m phi wf natXorName eq_refl he natModName ltac:(vm_compute; intuition)) as hmod.
  unfold op1,op2,value,number,cv in h.
  rewrite (NatWfGroundContext.zero env m phi hn),(NatWfGroundContext.successor env m phi hn 0),
    (NatWfGroundContext.successor env m phi hn 1),
    (NatWfDivMod.division env m phi structural wf hdiv a 2), (NatWfDivMod.division env m phi structural wf hdiv b 2),
    (NatWfDivMod.modulo env m phi structural wf hmod a 2), (NatWfDivMod.modulo env m phi structural wf hmod b 2),
    (NatWfGroundContext.add env m phi structural hadd (a mod 2) (b mod 2)), (NatWfDivMod.modulo env m phi structural wf hmod (a mod 2+b mod 2) 2),
    (NatWfGroundContext.ble env m phi structural hble 1 a) in h.
  assert (hpos : (1<=?a)=true) by (apply Nat.leb_le; lia); rewrite hpos in h; exact (h eq_refl).
Qed.
Lemma xor_zero : enabled natXorName -> forall b, op2 natXorName (number 0) (number b)=number b.
Proof.
  intros he b; pose proof (NatWfGroundContext.one env m phi wf natXorName eq_refl he 0 b _ _ (or_intror (or_introl eq_refl))) as h.
  change (op2 natBleName (op1 natSuccName (value natZeroName)) (number 0)=value boolFalseName ->
    op2 natXorName (number 0) (number b)=number b) in h.
  pose proof (NatWfGroundContext.nat_supported env m phi wf natXorName eq_refl he) as hn.
  pose proof (NatWfGroundContext.dependencies env m phi wf natXorName eq_refl he natBleName ltac:(vm_compute; intuition)) as hble.
  unfold op1,op2,value,number,cv in h.
  rewrite (NatWfGroundContext.zero env m phi hn),(NatWfGroundContext.successor env m phi hn 0),
    (NatWfGroundContext.ble env m phi structural hble 1 0) in h; exact (h eq_refl).
Qed.
Theorem xor : enabled natXorName -> forall a b, op2 natXorName (number a) (number b)=number (Nat.lxor a b).
Proof.
  intros he a; induction a as [a ih] using lt_wf_ind; intro b; destruct a as [|a].
  - rewrite Nat.lxor_0_l; apply xor_zero; exact he.
  - rewrite (xor_step he (S a) b ltac:(lia)), (ih (S a/2) (Nat.div_lt (S a) 2 ltac:(lia) ltac:(lia))).
    pose proof (NatWfGroundContext.dependencies env m phi wf natXorName eq_refl he natMulName ltac:(vm_compute; intuition)) as hmul.
    pose proof (NatWfGroundContext.dependencies env m phi wf natXorName eq_refl he natAddName ltac:(vm_compute; intuition)) as hadd.
    unfold op2,value,number,cv.
    rewrite (NatWfGroundContext.mul env m phi structural hmul 2 (Nat.lxor (S a/2) (b/2))),
      (NatWfGroundContext.add env m phi structural hadd).
    f_equal; symmetry; apply NatBitRecurrences.xor.
Qed.
End Arithmetic.
End NatWfBits.
Print Assumptions NatWfBits.land.
Print Assumptions NatWfBits.lor.
Print Assumptions NatWfBits.xor.
