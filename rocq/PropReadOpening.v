(** Opening a dependent-function binder preserves the exact positive
    type-sort reader answer, including bound-variable type-former heads. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SyntaxEquality LevelCompare BlockInstall PropRead PropReadInstantiation.
Unset Implicit Arguments.
Module PropReadOpening.
Import BlockInstallation PropRead PropReadInstantiation.
Lemma num_inst_ne : forall e v k, getAppFn e<>EBVar k -> numArgs(instantiate1 e v k)=numArgs e.
Proof.
  induction e; intros v k hn; cbn [instantiate1 getAppFn numArgs] in *; try reflexivity.
  - destruct (n=?k) eqn:he; [apply Nat.eqb_eq in he; subst; contradiction|].
    destruct(k <? n); reflexivity.
  - rewrite IHe1 by exact hn; reflexivity.
Qed.
Lemma head_inst_ne : forall e v k, getAppFn e<>EBVar k -> getAppFn(instantiate1 e v k)=instantiate1(getAppFn e) v k.
Proof.
  induction e; intros v k hn; cbn [instantiate1 getAppFn] in *; try reflexivity.
  - destruct(n=?k) eqn:he; [apply Nat.eqb_eq in he; subst; contradiction|].
    destruct(k <? n); reflexivity.
  - apply IHe1; exact hn.
Qed.
Lemma head_inst_fvar : forall e i A j, getAppFn e=EBVar j ->
  numArgs(instantiate1 e (EFVar i A) j)=numArgs e /\ getAppFn(instantiate1 e (EFVar i A) j)=EFVar i A.
Proof.
  induction e; intros i A j hh; cbn [getAppFn] in hh; try discriminate.
  - inversion hh; subst; cbn [instantiate1]; rewrite Nat.eqb_refl; split; reflexivity.
  - destruct (IHe1 i A j hh) as [hn hf]; cbn [instantiate1 numArgs getAppFn]; rewrite hn,hf; auto.
Qed.
Lemma go_head : forall env root X d,
  (forall A B, X<>EForall A B) -> (forall u, X<>ESort u) ->
  typeSortPWGo env root X d=headTypePW env root d (getAppFn X) (numArgs X).
Proof. intros env root X d hp hs; destruct X; try reflexivity; exfalso; [eapply hs|eapply hp]; reflexivity. Qed.
Lemma nonpi_open : forall X i A j,
  (forall D B, X<>EForall D B) -> forall D B, instantiate1 X (EFVar i A) j<>EForall D B.
Proof.
  intros X i A j h D B; destruct X; cbn [instantiate1]; try discriminate; [|exfalso; apply (h X1 X2); reflexivity].
  destruct(n=?j); [discriminate|destruct(j <? n); discriminate].
Qed.
Lemma nonsort_open : forall X i A j,
  (forall u, X<>ESort u) -> forall u, instantiate1 X (EFVar i A) j<>ESort u.
Proof.
  intros X i A j h u; destruct X; cbn [instantiate1]; try discriminate; [|exfalso; apply (h l); reflexivity].
  destruct(n=?j); [discriminate|destruct(j <? n); discriminate].
Qed.
Theorem open_head : forall env A B i X j pw,
  (forall D E, X<>EForall D E) -> (forall u, X<>ESort u) ->
  typeSortPWGo env (EForall A B) X (S j)=Some pw ->
  typeSortPWGo env (instantiate1 B (EFVar i A) 0) (instantiate1 X (EFVar i A) j) j=Some pw.
Proof.
  intros env A B i X j pw hpi hsort hp.
  rewrite (go_head env (EForall A B) X (S j) hpi hsort) in hp.
  rewrite (go_head env (instantiate1 B (EFVar i A) 0) (instantiate1 X (EFVar i A) j) j
    (nonpi_open X i A j hpi) (nonsort_open X i A j hsort)).
  destruct (expr_eq_dec (getAppFn X) (EBVar j)) as [hh|hh].
  - destruct (head_inst_fvar X i A j hh) as [hn hf]; rewrite hn,hf.
    rewrite hh in hp; cbn [headTypePW] in hp.
    assert (hj : (j <? S j)=true) by (apply Nat.ltb_lt; lia).
    rewrite hj in hp; replace (S j-1-j) with 0 in hp by lia; exact hp.
  - rewrite num_inst_ne,head_inst_ne by exact hh.
    destruct (getAppFn X) as [k|k ty|u|c us|f a|D b|D E|D a b|lit|sn idx sub] eqn:hhead;
      cbn [headTypePW] in hp; try discriminate; try exact hp.
    cbn [instantiate1].
    destruct(k <? S j) eqn:hk; [|discriminate].
    apply Nat.ltb_lt in hk; assert(hkj:k<j) by (assert(k<>j) by congruence; lia).
    assert(he:(k=?j)=false) by(apply Nat.eqb_neq;lia).
    assert(hl:(j <? k)=false) by(apply Nat.ltb_ge;lia).
    rewrite he,hl; cbn [headTypePW]; rewrite (proj2 (Nat.ltb_lt k j) hkj).
    replace (S j-1-k) with (S(j-1-k)) in hp by lia; cbn [binderDom] in hp.
    destruct(binderDom (j-1-k) B) as [D|] eqn:hD; [|discriminate].
    rewrite (binder_inst (j-1-k) B (EFVar i A) 0 D hD).
    eapply residual_inst; exact hp.
Qed.
Theorem open_go : forall env A B i X j pw,
  typeSortPWGo env (EForall A B) X (S j)=Some pw ->
  typeSortPWGo env (instantiate1 B (EFVar i A) 0) (instantiate1 X (EFVar i A) j) j=Some pw.
Proof.
  intros env A B i X; induction X; intros j pw h;
    try (apply open_head; [intros; discriminate|intros; discriminate|exact h]).
  - exact h.
  - cbn [typeSortPWGo instantiate1] in h |- *; exact (IHX2 (S j) pw h).
Qed.
Theorem forall_open : forall env A B i pw,
  typeSortPW env (EForall A B)=Some pw -> typeSortPW env (instantiate1 B (EFVar i A) 0)=Some pw.
Proof. intros; exact (open_go env A B i B 0 pw H). Qed.
End PropReadOpening.
Print Assumptions PropReadOpening.forall_open.
