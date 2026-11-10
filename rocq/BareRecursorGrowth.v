(** The temporary bare recursor model has exactly the constructed final
    graph values and is a genuine fresh extension of the constructor model.
    Only the new recursor metadata is changed; prior recursors retain their
    complete stored rules. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Semantics BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  SignatureReading BareRecursorModel BareRecursorFacts EnvironmentGrowth RetagPrefixGrowth.
Import ListNotations.
Unset Implicit Arguments.
Module BareRecursorGrowth.
Import BlockInstallation BlockRecursors GeneratedRecursorCheck.
Module B:=InductiveBlocks.
Lemma stored_prefix:forall entries find p i env,exists xs,
  env_consts(consBlockRecsT find p i entries env)=xs++env_consts env /\
  env_tables(consBlockRecsT find p i entries env)=env_tables env.
Proof.
  induction entries as[|[cv[m rhs]]rest ih];intros find p i env.
  - exists[];split;reflexivity.
  - cbn[consBlockRecsT];destruct(ih find p(S i)(mkEnv(CIRec cv(B.majorIdxAt p i)(B.rulePrefixAt p i)(tgtStoredRules find cv(B.rulePrefixAt p i)m rhs)::env_consts env)(env_tables env)))as[xs[hc ht]].
    exists(xs++[CIRec cv(B.majorIdxAt p i)(B.rulePrefixAt p i)(tgtStoredRules find cv(B.rulePrefixAt p i)m rhs)]).
    split;[rewrite hc;cbn[env_consts];rewrite <-app_assoc;reflexivity|exact ht].
Qed.
Lemma bare_prefix:forall entries p i env,exists xs,
  env_consts(B.consBlockRecsBare p i entries env)=xs++env_consts env.
Proof.
  induction entries as[|[cv ni]rest ih];intros p i env;[exists[];reflexivity|].
  cbn[B.consBlockRecsBare];destruct(ih p(S i)(mkEnv(CIRec cv(B.majorIdxAt p i)(B.rulePrefixAt p i)[]::env_consts env)(env_tables env)))as[xs hc].
  exists(xs++[CIRec cv(B.majorIdxAt p i)(B.rulePrefixAt p i)[]]);rewrite hc.
  cbn[env_consts];rewrite <-app_assoc;reflexivity.
Qed.
Lemma related_names:forall xs ys,Forall2 SignatureReading.Same xs ys->map ci_name xs=map ci_name ys.
Proof. intros xs ys hr;induction hr;[reflexivity|cbn[map];rewrite(SignatureReading.name_same _ _ H),IHhr;reflexivity]. Qed.
Section Models.
Context{V:Type}{ST:SetTheory V}.
Theorem growth:forall ops env envR g recOf cvs classes out p,
  classRecsRulesOk ops env envR g recOf cvs classes=ret out->forall (cval nextval:Name->(Name->nat)->V),
  EnvironmentGrowth.Grows env cval(consBlockRecsT(Env_find env)p 0 out env)nextval->
  EnvironmentGrowth.Grows env cval(classFeR p(genClasses g)cvs classes env)nextval.
Proof.
  intros ops env envR g recOf cvs classes out p hr cval nextval hg.
  destruct(stored_prefix out(Env_find env)p 0 env)as[xs[hc ht]].
  destruct(bare_prefix (map(fun q=>(fst q,majorNumIndices(nth(snd q)(genClasses g)defaultMajor)))(combine cvs classes)) p 0 env)as[ys hy].
  change(env_consts(classFeR p(genClasses g)cvs classes env)=ys++env_consts env)in hy.
  assert(hnames:map ci_name xs=map ci_name ys).
  { pose proof(related_names _ _(proj1(BareRecursorModel.checked ops env envR g recOf cvs classes out p hr)))as hn.
    rewrite hc,hy,!map_app in hn;apply app_inv_tail in hn;symmetry;exact hn. }
  pose proof(RetagPrefixGrowth.prefix _ _ _ _ hg xs ys hc ht hnames)as hretag.
  assert(he:classFeR p(genClasses g)cvs classes env=mkEnv(ys++env_consts env)(env_tables env)).
  { destruct(classFeR p(genClasses g)cvs classes env)as[cs ts]eqn:he.
    cbn[env_consts]in hy;rewrite hy;f_equal.
    pose proof(BareRecursorFacts.class_tables p(genClasses g)cvs classes env)as hts;rewrite he in hts;exact hts. }
  rewrite he;exact hretag.
Qed.
Theorem installed:forall ops env envR g recOf cvs classes out p hr (model:EnvModel env)
  (final:EnvModel(consBlockRecsT(Env_find env)p 0 out env)),
  EnvironmentGrowth.Grows env(em_cval model)(consBlockRecsT(Env_find env)p 0 out env)(em_cval final)->
  EnvironmentGrowth.Grows env(em_cval model)(classFeR p(genClasses g)cvs classes env)
    (em_cval(BareRecursorModel.installed ops env envR g recOf cvs classes out p hr final)).
Proof. intros;apply(growth _ _ _ _ _ _ _ _ _ hr);assumption. Qed.
End Models.
End BareRecursorGrowth.
Print Assumptions BareRecursorGrowth.installed.
