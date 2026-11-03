(** Successful source WF gate implies every installed characteristic clause.
    Proof terms, frames, contexts, typing and self-substitution are derived
    from the actual gate; no characteristic equation is assumed. *)
From Stdlib Require Import Lists.List Bool.Bool micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel BlockInstall CoreNative CoreReduction
  OpenTyping SourceFrame SourceContext SourceClaims SourceKnot SourceValues LiteralSound GrowingReading
  NatOperationChecks NatEquationContext NatEquationInstall NatWfChecks NatWfRunFacts NatWfCertificate
  NatWfTyping NatWfStatements NatWfFrames NatWfContext NatWfClauses.
Import ListNotations.
Unset Implicit Arguments.
Module NatWfAccepted.
Import BlockInstallation CoreNative CoreReduction OpenTyping SourceFrame SourceContext NatOperationChecks
  NatEquationContext NatWfChecks NatWfTyping NatWfContext.
Lemma name_not_nat : forall c, Name_mem c natOpWfNames=true -> Name_eqb c natName=false.
Proof.
  intros c hc; unfold natOpWfNames,natDivModNames in hc; cbn [Name_mem] in hc.
  repeat (apply orb_true_iff in hc; destruct hc as [hc|hc]); try discriminate;
    apply Name_eqb_eq in hc; subst c; reflexivity.
Qed.
Lemma proof_for_statement : forall A B (R:A->B->Prop) xs ys,
  Forall2 R xs ys -> forall x, In x xs -> exists y, R x y.
Proof.
  intros A B R xs ys h; induction h as [|x y xs ys hxy hrest ih]; intros z hi; [contradiction|].
  destruct hi as [->|hi]; [exists y; exact hxy|apply ih; exact hi].
Qed.
Definition Holds {V : Type} `{ST : SetTheory V} (env : Env) (cv : Name->(Name->nat)->V) phi stmt :=
  forall rho, Sat cv env phi gamma rho ->
  Forall (fun h=>exists witness, witness ∈ˢ interp cv env phi rho (readAt 2 h)) (fst stmt) ->
  exists witness, witness ∈ˢ interp cv env phi rho (readAt 2 (snd stmt)).
Section Accepted.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (r : Calls).
Hypothesis calls : forall phi, SourceKnot.Sound env m phi r.
Variable (cv : ConstantVal) (value : Expr) (hint : ReducibilityHint).
Let ops := checkerOps r.
Hypothesis checked_type : checkConstantVal ops env cv=ret tt.
Hypothesis checked_value : SourceValues.checkValue ops env cv value=ret tt.
Let outEnv := NatEquationInstall.outEnv env cv value hint.
Let outModel := NatEquationInstall.outModel env m r calls cv value hint checked_type checked_value.
Hypothesis wf_name : Name_mem (cv_name cv) natOpWfNames=true.
Lemma before_nat : divModEnvGuard outEnv (cv_name cv)=true ->
  LiteralSound.MonoDecl env natName (ESort (LSucc LZero)) /\ LiteralSound.MonoDecl outEnv natName (ESort (LSucc LZero)).
Proof.
  intro h; unfold divModEnvGuard in h; repeat rewrite andb_true_iff in h; destruct h as [[[[hg _] _] _] _].
  unfold natOpGuard in hg; repeat rewrite andb_true_iff in hg; destruct hg as [[hn _] _].
  destruct (LiteralSound.nat_guard outEnv hn) as [hNat _]; split; [|exact hNat].
  destruct hNat as [ci [hf [hl ht]]]; exists ci; split; [|auto].
  unfold outEnv,NatEquationInstall.outEnv,Env_find in hf; cbn [env_consts find_const] in hf.
  change (ci_name (CIDefn cv value hint)) with (cv_name cv) in hf; rewrite (name_not_nat (cv_name cv) wf_name) in hf; exact hf.
Qed.
Lemma reflect_sat : forall phi rho,
  LiteralSound.MonoDecl env natName (ESort (LSucc LZero)) ->
  Sat (em_cval outModel) outEnv phi gamma rho -> Sat (em_cval m) env phi gamma rho.
Proof.
  intros phi rho hn hs; destruct (NatEquationContext.sat_members outEnv outModel phi rho hs) as [hy hx].
  pose proof (proj1 (NatEquationContext.nat_grade env m phi hn rho)) as hw.
  pose proof (proj1 (GrowingReading.typed env (em_cval m) outEnv (em_cval outModel)
    (NatEquationInstall.growth env m r calls cv value hint checked_type checked_value) phi natTy rho hw)) as he.
  apply (NatEquationContext.members_sat env m phi hn rho).
  - exact (eq_ind _ (fun T=>rho 0 ∈ˢ T) hy _ he).
  - exact (eq_ind _ (fun T=>rho 1 ∈ˢ T) hx _ he).
Qed.
Theorem clauses : forall pins,
  checkDivModPin ops pins env outEnv (cv_name cv)=ret tt -> forall phi,
  Forall (Holds outEnv (em_cval outModel) phi) (divModCertStmts (cv_name cv)).
Proof.
  intros pins hcheck phi.
  pose proof (proj1 (NatWfRunFacts.checked ops pins env outEnv (cv_name cv) hcheck)) as hguard.
  destruct (before_nat hguard) as [hOldNat hNewNat].
  pose proof (proj2 (NatWfRunFacts.native_pins ops pins env outEnv (cv_name cv) wf_name hcheck)) as hself.
  unfold outEnv in hself; unfold natOpStoredOk in hself; rewrite (NatEquationInstall.own_lookup env cv value hint) in hself.
  apply andb_true_iff in hself as [hparams _]; cbn [toConstantVal] in hparams.
  assert (no_params : cv_lparams cv=[]) by (destruct (cv_lparams cv); [reflexivity|discriminate]).
  destruct (NatWfCertificate.selected env m r calls phi pins outEnv (cv_name cv) hcheck)
    as [cv' [value' [hint' [ps [hf [hp [hpg [hcg [htp [hvp hcert]]]]]]]]]].
  unfold outEnv in hf; rewrite (NatEquationInstall.own_lookup env cv value hint) in hf; inversion hf; subst cv' value' hint'.
  apply Forall_forall; intros [hyps target] hin.
  destruct (proof_for_statement _ _ _ _ _ hcert _ hin) as [proof hc].
  destruct (NatWfFrames.statement (cv_name cv) (hyps,target) wf_name hin) as [hhyps [[hft [hlt hfragt]] hlen]].
  cbn [fst snd] in hhyps,hft,hlt,hfragt,hlen.
  pose proof (NatWfStatements.all_typed outEnv 2 gamma (cv_name cv) wf_name hguard ltac:(unfold NatSlots; split; [lia|split; reflexivity])) as htyped.
  apply Forall_forall with (x:=(hyps,target)) in htyped; [|exact hin]; cbn [fst snd] in htyped; destruct htyped as [htypes _].
  unfold Holds; cbn [fst snd]; intros rho hs hmembers; pose proof (reflect_sat phi rho hOldNat hs) as hsold.
  destruct hyps as [|h1 rest]; [cbn in hlen; lia|].
  destruct rest as [|h2 rest].
  - inversion hhyps as [|? ? hsyn1 _]; subst; destruct hsyn1 as [hf1 [hl1 hfrag1]].
    inversion htypes as [|? ? htype1 _]; subst.
    inversion hmembers as [|? ? hmem1 _]; subst.
    pose proof (NatWfStatements.all_typed outEnv 4 (gamma4 h1 natTy) (cv_name cv) wf_name hguard ltac:(unfold NatSlots; split; [lia|split; reflexivity])) as h4.
    apply Forall_forall with (x:=([h1],target)) in h4; [|exact hin]; cbn [fst snd] in h4.
    exact (NatWfClauses.one env m r calls cv value hint checked_type checked_value no_params hOldNat hNewNat
      phi h1 target proof hc hf1 hl1 hfrag1 hft hlt hfragt htype1 (proj2 h4) rho hsold hmem1).
  - destruct rest; [|cbn in hlen; lia].
    inversion hhyps as [|? ? hsyn1 hrest]; subst; inversion hrest as [|? ? hsyn2 _]; subst.
    destruct hsyn1 as [hf1 [hl1 hfrag1]], hsyn2 as [hf2 [hl2 hfrag2]].
    inversion htypes as [|? ? htype1 htRest]; subst; inversion htRest as [|? ? htype2 _]; subst.
    inversion hmembers as [|? ? hmem1 hmRest]; subst; inversion hmRest as [|? ? hmem2 _]; subst.
    pose proof (NatWfStatements.all_typed outEnv 4 (gamma4 h1 h2) (cv_name cv) wf_name hguard ltac:(unfold NatSlots; split; [lia|split; reflexivity])) as h4.
    apply Forall_forall with (x:=([h1;h2],target)) in h4; [|exact hin]; cbn [fst snd] in h4.
    exact (NatWfClauses.two env m r calls cv value hint checked_type checked_value no_params hOldNat
      phi h1 h2 target proof hc hf1 hl1 hfrag1 hf2 hl2 hfrag2 hft hlt hfragt htype1 htype2 (proj2 h4) rho hsold hmem1 hmem2).
Qed.
End Accepted.
End NatWfAccepted.
Print Assumptions NatWfAccepted.clauses.
