(** The actual checked division/modulo clauses determine native results by
    strong induction on the dividend. No arithmetic reading is assumed. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Arith.Wf_nat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics CoreNative NatOperationChecks
  NatRecurrenceValues NatRecurrenceGround NatEquationInvariant NatWfChecks NatWfInvariant NatWfGroundContext.
Import ListNotations.
Unset Implicit Arguments.
Module NatWfDivMod.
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
Lemma div_step : enabled natDivName -> forall a b, 0<b -> b<=a ->
  op2 natDivName (number a) (number b)=op1 natSuccName (op2 natDivName (number (a-b)) (number b)).
Proof.
  intros he a b hb hba.
  pose proof (NatWfGroundContext.two env m phi wf natDivName eq_refl he a b _ _ _ (or_introl eq_refl)) as h.
  change (op2 natBleName (number b) (number a)=value boolTrueName ->
    op2 natBleName (op1 natSuccName (value natZeroName)) (number b)=value boolTrueName ->
    op2 natDivName (number a) (number b)=op1 natSuccName (op2 natDivName (op2 natSubName (number a) (number b)) (number b))) in h.
  pose proof (NatWfGroundContext.nat_supported env m phi wf natDivName eq_refl he) as hn.
  pose proof (NatWfGroundContext.dependencies env m phi wf natDivName eq_refl he natBleName (or_intror (or_intror (or_introl eq_refl)))) as hble.
  pose proof (NatWfGroundContext.dependencies env m phi wf natDivName eq_refl he natSubName (or_intror (or_introl eq_refl))) as hsub.
  unfold op1,op2,value,number,cv in h.
  rewrite (NatWfGroundContext.zero env m phi hn),(NatWfGroundContext.successor env m phi hn 0),
    (NatWfGroundContext.sub env m phi structural hsub a b),
    (NatWfGroundContext.ble env m phi structural hble b a),
    (NatWfGroundContext.ble env m phi structural hble 1 b) in h.
  assert (hba' : (b<=?a)=true) by (apply Nat.leb_le; exact hba).
  assert (hb' : (1<=?b)=true) by (apply Nat.leb_le; lia).
  rewrite hba',hb' in h; exact (h eq_refl eq_refl).
Qed.
Lemma div_small : enabled natDivName -> forall a b, a<b -> op2 natDivName (number a) (number b)=number 0.
Proof.
  intros he a b hab.
  pose proof (NatWfGroundContext.one env m phi wf natDivName eq_refl he a b _ _ (or_intror (or_introl eq_refl))) as h.
  change (op2 natBleName (number b) (number a)=value boolFalseName -> op2 natDivName (number a) (number b)=value natZeroName) in h.
  pose proof (NatWfGroundContext.nat_supported env m phi wf natDivName eq_refl he) as hn.
  pose proof (NatWfGroundContext.dependencies env m phi wf natDivName eq_refl he natBleName (or_intror (or_intror (or_introl eq_refl)))) as hble.
  unfold op1,op2,value,number,cv in h.
  rewrite (NatWfGroundContext.zero env m phi hn),(NatWfGroundContext.ble env m phi structural hble b a) in h.
  assert (hba' : (b<=?a)=false) by (apply Nat.leb_gt; exact hab).
  rewrite hba' in h; exact (h eq_refl).
Qed.
Lemma div_zero : enabled natDivName -> forall a, op2 natDivName (number a) (number 0)=number 0.
Proof.
  intros he a; pose proof (NatWfGroundContext.one env m phi wf natDivName eq_refl he a 0 _ _ (or_intror (or_intror (or_introl eq_refl)))) as h.
  change (op2 natBleName (op1 natSuccName (value natZeroName)) (number 0)=value boolFalseName -> op2 natDivName (number a) (number 0)=value natZeroName) in h.
  pose proof (NatWfGroundContext.nat_supported env m phi wf natDivName eq_refl he) as hn.
  pose proof (NatWfGroundContext.dependencies env m phi wf natDivName eq_refl he natBleName (or_intror (or_intror (or_introl eq_refl)))) as hble.
  unfold op1,op2,value,number,cv in h.
  rewrite (NatWfGroundContext.zero env m phi hn),(NatWfGroundContext.successor env m phi hn 0),
    (NatWfGroundContext.ble env m phi structural hble 1 0) in h; exact (h eq_refl).
Qed.
Lemma mod_step : enabled natModName -> forall a b, 0<b -> b<=a ->
  op2 natModName (number a) (number b)=op2 natModName (number (a-b)) (number b).
Proof.
  intros he a b hb hba.
  pose proof (NatWfGroundContext.two env m phi wf natModName eq_refl he a b _ _ _ (or_introl eq_refl)) as h.
  change (op2 natBleName (number b) (number a)=value boolTrueName ->
    op2 natBleName (op1 natSuccName (value natZeroName)) (number b)=value boolTrueName ->
    op2 natModName (number a) (number b)=op2 natModName (op2 natSubName (number a) (number b)) (number b)) in h.
  pose proof (NatWfGroundContext.nat_supported env m phi wf natModName eq_refl he) as hn.
  pose proof (NatWfGroundContext.dependencies env m phi wf natModName eq_refl he natBleName (or_intror (or_intror (or_introl eq_refl)))) as hble.
  pose proof (NatWfGroundContext.dependencies env m phi wf natModName eq_refl he natSubName (or_intror (or_introl eq_refl))) as hsub.
  unfold op1,op2,value,number,cv in h.
  rewrite (NatWfGroundContext.zero env m phi hn),(NatWfGroundContext.successor env m phi hn 0),
    (NatWfGroundContext.sub env m phi structural hsub a b),
    (NatWfGroundContext.ble env m phi structural hble b a),
    (NatWfGroundContext.ble env m phi structural hble 1 b) in h.
  assert (hba' : (b<=?a)=true) by (apply Nat.leb_le; exact hba).
  assert (hb' : (1<=?b)=true) by (apply Nat.leb_le; lia).
  rewrite hba',hb' in h; exact (h eq_refl eq_refl).
Qed.
Lemma mod_small : enabled natModName -> forall a b, a<b -> op2 natModName (number a) (number b)=number a.
Proof.
  intros he a b hab.
  pose proof (NatWfGroundContext.one env m phi wf natModName eq_refl he a b _ _ (or_intror (or_introl eq_refl))) as h.
  change (op2 natBleName (number b) (number a)=value boolFalseName -> op2 natModName (number a) (number b)=number a) in h.
  pose proof (NatWfGroundContext.dependencies env m phi wf natModName eq_refl he natBleName (or_intror (or_intror (or_introl eq_refl)))) as hble.
  unfold op1,op2,value,number,cv in h.
  rewrite (NatWfGroundContext.ble env m phi structural hble b a) in h.
  assert (hba' : (b<=?a)=false) by (apply Nat.leb_gt; exact hab).
  rewrite hba' in h; exact (h eq_refl).
Qed.
Lemma mod_zero : enabled natModName -> forall a, op2 natModName (number a) (number 0)=number a.
Proof.
  intros he a; pose proof (NatWfGroundContext.one env m phi wf natModName eq_refl he a 0 _ _ (or_intror (or_intror (or_introl eq_refl)))) as h.
  change (op2 natBleName (op1 natSuccName (value natZeroName)) (number 0)=value boolFalseName -> op2 natModName (number a) (number 0)=number a) in h.
  pose proof (NatWfGroundContext.nat_supported env m phi wf natModName eq_refl he) as hn.
  pose proof (NatWfGroundContext.dependencies env m phi wf natModName eq_refl he natBleName (or_intror (or_intror (or_introl eq_refl)))) as hble.
  unfold op1,op2,value,number,cv in h.
  rewrite (NatWfGroundContext.zero env m phi hn),(NatWfGroundContext.successor env m phi hn 0),
    (NatWfGroundContext.ble env m phi structural hble 1 0) in h; exact (h eq_refl).
Qed.
Theorem division : enabled natDivName -> forall a b, op2 natDivName (number a) (number b)=number (a/b).
Proof.
  intros he a; induction a as [a ih] using lt_wf_ind; intro b; destruct b as [|b].
  - rewrite Nat.div_0_r; apply div_zero; exact he.
  - destruct (Nat.leb (S b) a) eqn:hle.
    + apply Nat.leb_le in hle.
      rewrite (div_step he a (S b) ltac:(lia) hle), (ih (a-S b) ltac:(lia)).
      transitivity (number (S ((a-S b)/S b))).
      * exact (NatWfGroundContext.successor env m phi (NatWfGroundContext.nat_supported env m phi wf natDivName eq_refl he) _).
      * f_equal; replace a with ((a-S b)+1*S b) at 2 by lia.
        rewrite Nat.div_add by lia; lia.
    + apply Nat.leb_gt in hle; rewrite Nat.div_small by exact hle; apply div_small; assumption.
Qed.
Theorem modulo : enabled natModName -> forall a b, op2 natModName (number a) (number b)=number (a mod b).
Proof.
  intros he a; induction a as [a ih] using lt_wf_ind; intro b; destruct b as [|b].
  - rewrite Nat.mod_0_r; apply mod_zero; exact he.
  - destruct (Nat.leb (S b) a) eqn:hle.
    + apply Nat.leb_le in hle; rewrite (mod_step he a (S b) ltac:(lia) hle), (ih (a-S b) ltac:(lia)).
      f_equal; replace a with ((a-S b)+1*S b) at 2 by lia; rewrite Nat.Div0.mod_add; reflexivity.
    + apply Nat.leb_gt in hle; rewrite Nat.mod_small by exact hle; apply mod_small; assumption.
Qed.
End Arithmetic.
End NatWfDivMod.
Print Assumptions NatWfDivMod.division.
Print Assumptions NatWfDivMod.modulo.
