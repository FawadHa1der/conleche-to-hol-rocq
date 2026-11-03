(** Bound-variable substitution for the exact head readers. Wrapper
    commutation retains the sole exceptional substituted-head case. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SyntaxEquality LevelCompare BlockInstall PropRead SourceIdentitySpines.
Import ListNotations.
Unset Implicit Arguments.
Module PropReadInstantiation.
Import BlockInstallation PropRead.
Lemma app_inst_const : forall e v k c us, getAppFn e=EConst c us ->
  getAppFn (instantiate1 e v k)=EConst c us /\
  getAppArgs (instantiate1 e v k)=map (fun x=>instantiate1 x v k) (getAppArgs e).
Proof.
  induction e; intros v k c us hh; cbn [getAppFn] in hh; try discriminate.
  - inversion hh; subst; split; reflexivity.
  - destruct (IHe1 v k c us hh) as [hf ha]; cbn [instantiate1 getAppFn getAppArgs]; rewrite hf,ha,map_app; reflexivity || auto.
Qed.
Lemma app_inst_not_const : forall e v k,
  (forall c us, getAppFn e<>EConst c us) -> getAppFn e<>EBVar k ->
  forall c us, getAppFn (instantiate1 e v k)<>EConst c us.
Proof.
  induction e; intros v k hn hb c us; cbn [instantiate1 getAppFn] in *; try discriminate.
  - destruct (n =? k) eqn:he; [apply Nat.eqb_eq in he; subst; contradiction|].
    destruct (k <? n); discriminate.
  - exact (hn c us).
  - exact (IHe1 v k hn hb c us).
Qed.
Lemma unwrap_nonconst : forall env fuel e,
  (forall c us, getAppFn e<>EConst c us) -> unwrapIdDefs env (S fuel) e=e.
Proof. intros env fuel e h; cbn [unwrapIdDefs]; destruct (getAppFn e); try reflexivity; exfalso; eapply h; reflexivity. Qed.
Lemma unwrap_nonconst_inst : forall env fuel e v k,
  (forall c us, getAppFn e<>EConst c us) ->
  unwrapIdDefs env (S fuel) (instantiate1 e v k)=instantiate1 (unwrapIdDefs env (S fuel) e) v k \/
  getAppFn (unwrapIdDefs env (S fuel) e)=EBVar k.
Proof.
  intros env fuel e v k hn; rewrite (unwrap_nonconst env fuel e hn).
  destruct (expr_eq_dec (getAppFn e) (EBVar k)) as [he|he]; [right; exact he|left].
  apply unwrap_nonconst; exact (app_inst_not_const e v k hn he).
Qed.
Theorem unwrap_inst : forall env fuel e v k,
  unwrapIdDefs env fuel (instantiate1 e v k)=instantiate1 (unwrapIdDefs env fuel e) v k \/
  getAppFn (unwrapIdDefs env fuel e)=EBVar k.
Proof.
  intros env fuel; induction fuel as [|fuel ih]; intros e v k; [left; reflexivity|].
  destruct (getAppFn e) as [j|j ty|u|c us|f a|A b|A B|A a b|lit|sn i sub] eqn:hh;
    try (apply unwrap_nonconst_inst; intros c' us'; rewrite hh; discriminate).
  destruct (app_inst_const e v k c us hh) as [hf ha].
  cbn [unwrapIdDefs]; rewrite hh,hf,ha,length_map.
  destruct (Env_find env c) as [ci|]; [|left; reflexivity].
  destruct ci as [cv|cv value hint|cv|cv caps|cv np nf|cv maj pre rules]; try (left; reflexivity).
  destruct (lamProj 0 value) as [[n j]|]; [|left; reflexivity].
  destruct ((n <=? length(getAppArgs e)) && (length(getAppArgs e)=?n)); [|left; reflexivity].
  rewrite (map_nth (fun x=>instantiate1 x v k) (getAppArgs e) e (n-1-j)); apply ih.
Qed.
Lemma peel_succ : forall env n e,
  peelPisW env (S n) e=match unwrapIdDefs env 4 e with EForall _ b=>peelPisW env n b|_=>None end.
Proof. intros env n e; destruct e; reflexivity. Qed.
Theorem peel_sort_inst : forall env n e v k u,
  peelPisW env n e=Some(ESort u) -> peelPisW env n (instantiate1 e v k)=Some(ESort u).
Proof.
  intros env n; induction n as [|n ih]; intros e v k u hp.
  - change (Some(unwrapIdDefs env 4 e)=Some(ESort u)) in hp; injection hp as he; change (unwrapIdDefs env 4 e=ESort u) in he.
    change (Some(unwrapIdDefs env 4 (instantiate1 e v k))=Some(ESort u)).
    destruct (unwrap_inst env 4 e v k) as [hc|hc]; rewrite he in hc; [rewrite hc; reflexivity|discriminate].
  - rewrite !peel_succ in hp |- *.
    destruct (unwrapIdDefs env 4 e) eqn:hu; try discriminate.
    destruct (unwrap_inst env 4 e v k) as [hc|hc]; rewrite hu in hc; [|discriminate].
    rewrite hc; cbn [instantiate1]; eapply ih; exact hp.
Qed.
Lemma residual_inv : forall o pw, residualPW o=Some pw -> exists u, o=Some(ESort u) /\ pw=UniverseCompare.zeronessOf u.
Proof. intros [e|] pw h; [destruct e|]; try discriminate; inversion h; eauto. Qed.
Theorem residual_inst : forall env n e v k pw,
  residualPW (peelPisW env n e)=Some pw -> residualPW (peelPisW env n (instantiate1 e v k))=Some pw.
Proof. intros; destruct (residual_inv _ _ H) as [u [hu ->]]; rewrite (peel_sort_inst env n e v k u hu); reflexivity. Qed.
Lemma binder_inst : forall j e v k D,
  binderDom j e=Some D -> binderDom j (instantiate1 e v k)=Some(instantiate1 D v (k+j)).
Proof.
  induction j; intros e v k D h; destruct e; try discriminate; cbn [binderDom instantiate1] in *.
  - inversion h; subst; rewrite Nat.add_0_r; reflexivity.
  - rewrite (IHj e2 v (S k) D h); f_equal; f_equal; lia.
Qed.
Lemma args_length : forall e, numArgs e=length(getAppArgs e).
Proof. induction e; cbn [numArgs getAppArgs]; try reflexivity; rewrite length_app,IHe1; cbn; lia. Qed.
Fixpoint proofDepth e := match e with ELam _ b | ELet _ _ b=>S(proofDepth b)|EApp f _=>S(proofDepth f)|_=>0 end.
Theorem proof_inst : forall e env v k pw,
  proofPW env e=Some pw -> proofPW env (instantiate1 e v k)=Some pw /\ proofDepth (instantiate1 e v k)=proofDepth e.
Proof.
  induction e; intros env v k pw h; cbn [proofPW headProofPW] in h; try discriminate;
    cbn [instantiate1 proofPW proofDepth]; try (split; [exact h|reflexivity]).
  - destruct (IHe1 env v k pw h) as [hp hd]; split; [exact hp|rewrite hd; reflexivity].
  - destruct (IHe2 env v (S k) pw h) as [hp hd]; split; [exact hp|rewrite hd; reflexivity].
  - destruct (IHe3 env v (S k) pw h) as [hp hd]; split; [exact hp|rewrite hd; reflexivity].
Qed.
End PropReadInstantiation.
Print Assumptions PropReadInstantiation.peel_sort_inst.
Print Assumptions PropReadInstantiation.proof_inst.
