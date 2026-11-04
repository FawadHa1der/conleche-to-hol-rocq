(** The exact bulk substitution is the right-to-left single-substitution
    chain, including substitutions inside earlier replacement prefixes.
    No bound-variable closure premise is imposed on replacements. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Wf_nat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall ListInstantiation.
Import ListNotations.
Unset Implicit Arguments.
Module BulkFold.
Import BlockInstallation ListInstantiation.
Lemma forall_node:forall A B vs d,instantiateList(EForall A B)vs d=
  EForall(instantiateList A vs d)(instantiateList B vs(S d)).
Proof. intros;rewrite !instantiateList_equation;reflexivity. Qed.
Lemma let_node:forall A v b vs d,instantiateList(ELet A v b)vs d=
  ELet(instantiateList A vs d)(instantiateList v vs d)(instantiateList b vs(S d)).
Proof. intros;rewrite !instantiateList_equation;reflexivity. Qed.
Lemma proj_node:forall n i e vs d,instantiateList(EProj n i e)vs d=EProj n i(instantiateList e vs d).
Proof. intros;rewrite !instantiateList_equation;reflexivity. Qed.
Lemma fvar_node:forall i ty vs d,instantiateList(EFVar i ty)vs d=EFVar i ty.
Proof. intros;rewrite instantiateList_equation;reflexivity. Qed.
Lemma sort_node:forall u vs d,instantiateList(ESort u)vs d=ESort u.
Proof. intros;rewrite instantiateList_equation;reflexivity. Qed.
Lemma const_node:forall n us vs d,instantiateList(EConst n us)vs d=EConst n us.
Proof. intros;rewrite instantiateList_equation;reflexivity. Qed.
Lemma literal_node:forall l vs d,instantiateList(ELit l)vs d=ELit l.
Proof. intros;rewrite instantiateList_equation;reflexivity. Qed.
Lemma cons_bvar:forall vs,
  (forall j,j<length vs ->forall e v d,
    instantiateList e(v::firstn j vs)d=instantiate1(instantiateList e(firstn j vs)(S d))v d) ->
  forall i v d,instantiateList(EBVar i)(v::vs)d=instantiate1(instantiateList(EBVar i)vs(S d))v d.
Proof.
  intros vs ih i v d;rewrite !instantiateList_bvar.
  destruct(Nat.ltb i d)eqn:hid.
  - apply Nat.ltb_lt in hid.
    assert(his:(i <? S d)=true)by(apply Nat.ltb_lt;lia);rewrite his;cbn[instantiate1].
    assert(hne:(i=?d)=false)by(apply Nat.eqb_neq;lia).
    assert(hgt:(d <? i)=false)by(apply Nat.ltb_ge;lia);rewrite hne,hgt;reflexivity.
  - apply Nat.ltb_ge in hid;destruct(Nat.eqb i d)eqn:hed.
    + apply Nat.eqb_eq in hed;subst i;rewrite Nat.sub_diag;cbn[length nth firstn].
      assert(hds:(d <? S d)=true)by(apply Nat.ltb_lt;lia);rewrite hds;cbn[instantiate1].
      rewrite Nat.eqb_refl;reflexivity.
    + apply Nat.eqb_neq in hed.
      assert(his:(i <? S d)=false)by(apply Nat.ltb_ge;lia);rewrite his.
      set(j:=i-S d).
      assert(hidx:i-d=S j)by(unfold j;lia);rewrite hidx;cbn[length nth firstn].
      change ((if j <? length vs then instantiateList(nth j vs(EBVar 0))(v::firstn j vs)d else EBVar(i-S(length vs)))=
        instantiate1(if j <? length vs then instantiateList(nth j vs(EBVar 0))(firstn j vs)(S d)else EBVar(i-length vs))v d).
      destruct(Nat.ltb j(length vs))eqn:hj.
      * apply ih;apply Nat.ltb_lt;exact hj.
      * apply Nat.ltb_ge in hj;cbn[instantiate1].
        assert(hne:(i-length vs=?d)=false)by(apply Nat.eqb_neq;unfold j in hj;lia).
        assert(hgt:(d <? i-length vs)=true)by(apply Nat.ltb_lt;unfold j in hj;lia).
        rewrite hne,hgt;f_equal;lia.
Qed.
Theorem cons:forall vs e v d,instantiateList e(v::vs)d=instantiate1(instantiateList e vs(S d))v d.
Proof.
  assert(main:forall n vs,length vs=n ->forall e v d,
    instantiateList e(v::vs)d=instantiate1(instantiateList e vs(S d))v d).
  { intro n;induction n using lt_wf_ind;intros vs hn e;induction e;intros v d.
    - apply cons_bvar;intros j hj term value depth;apply(H(length(firstn j vs)));[rewrite length_firstn;lia|reflexivity].
    - rewrite !fvar_node;reflexivity.
    - rewrite !sort_node;reflexivity.
    - rewrite !const_node;reflexivity.
    - rewrite !instantiateList_app;cbn[instantiate1];rewrite IHe1,IHe2;reflexivity.
    - rewrite !instantiateList_lam;cbn[instantiate1];rewrite IHe1,IHe2;reflexivity.
    - rewrite !forall_node;cbn[instantiate1];rewrite IHe1,IHe2;reflexivity.
    - rewrite !let_node;cbn[instantiate1];rewrite IHe1,IHe2,IHe3;reflexivity.
    - rewrite !literal_node;reflexivity.
    - rewrite !proj_node;cbn[instantiate1];rewrite IHe;reflexivity. }
  intros;apply(main(length vs)vs eq_refl).
Qed.
Fixpoint chain e vs d:=match vs with[]=>e|v::vs=>instantiate1(chain e vs(S d))v d end.
Theorem chain_correct:forall vs e d,instantiateList e vs d=chain e vs d.
Proof. induction vs;intros;[reflexivity|rewrite cons;cbn[chain];rewrite IHvs;reflexivity]. Qed.
End BulkFold.
Print Assumptions BulkFold.cons.
Print Assumptions BulkFold.chain_correct.
