(** The real temporary recursor batch installs empty rule lists. Every
    successful lookup of an active recursor, an inductive former, or a
    constructor therefore comes from the prior environment. This is raw
    operational metadata preservation and requires no semantic model. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  SignatureReading SourceScopes.
Import ListNotations.
Unset Implicit Arguments.
Module BareRecursorFacts.
Import BlockInstallation BlockRecursors GeneratedRecursorCheck.
Module B:=InductiveBlocks.
Definition ActiveBack env env':=forall c cv mi rp rules,
  Env_find env' c=Some(CIRec cv mi rp rules)->rules<>[]->
  Env_find env c=Some(CIRec cv mi rp rules).
Definition DataBack env env':=forall c ci,
  Env_find env' c=Some ci->
  (match ci with CIInd _ _|CICtor _ _ _=>True|_=>False end)->Env_find env c=Some ci.
Lemma bare_active:forall env cv mi rp,
  ActiveBack env(mkEnv(CIRec cv mi rp[]::env_consts env)(env_tables env)).
Proof.
  intros env cv mi rp c found mi' rp' rules hf hn.
  change((if Name_eqb(cv_name cv)c then Some(CIRec cv mi rp[])else Env_find env c)=
    Some(CIRec found mi' rp' rules))in hf.
  destruct(Name_eqb(cv_name cv)c);[inversion hf;subst;exfalso;apply hn;reflexivity|exact hf].
Qed.
Lemma bare_data:forall env cv mi rp,
  DataBack env(mkEnv(CIRec cv mi rp[]::env_consts env)(env_tables env)).
Proof.
  intros env cv mi rp c ci hf hd.
  change((if Name_eqb(cv_name cv)c then Some(CIRec cv mi rp[])else Env_find env c)=Some ci)in hf.
  destruct(Name_eqb(cv_name cv)c);[inversion hf;subst ci;contradiction|exact hf].
Qed.
Theorem batch_active:forall rs p i env,ActiveBack env(B.consBlockRecsBare p i rs env).
Proof.
  induction rs as[|[cv ni]rs ih];intros p i env c found mi rp rules hf hn;[exact hf|].
  cbn[B.consBlockRecsBare]in hf.
  apply(bare_active env cv(B.majorIdxAt p i)(B.rulePrefixAt p i)c found mi rp rules);[|exact hn].
  exact(ih p(S i)_ c found mi rp rules hf hn).
Qed.
Theorem batch_data:forall rs p i env,DataBack env(B.consBlockRecsBare p i rs env).
Proof.
  induction rs as[|[cv ni]rs ih];intros p i env c ci hf hd;[exact hf|].
  cbn[B.consBlockRecsBare]in hf.
  apply(bare_data env cv(B.majorIdxAt p i)(B.rulePrefixAt p i)c ci);[|exact hd].
  exact(ih p(S i)_ c ci hf hd).
Qed.
Theorem class_active:forall p ms cvs classes env,ActiveBack env(classFeR p ms cvs classes env).
Proof. intros;apply batch_active. Qed.
Theorem class_data:forall p ms cvs classes env,DataBack env(classFeR p ms cvs classes env).
Proof. intros;apply batch_data. Qed.
Theorem batch_tables:forall rs p i env,
  env_tables(B.consBlockRecsBare p i rs env)=env_tables env.
Proof.
  induction rs as[|[cv ni]rs ih];intros p i env;[reflexivity|].
  cbn[B.consBlockRecsBare];rewrite ih;reflexivity.
Qed.
Theorem class_tables:forall p ms cvs classes env,
  env_tables(classFeR p ms cvs classes env)=env_tables env.
Proof. intros;apply batch_tables. Qed.
Theorem signature_scopes:forall env env',SignatureReading.Related env env'->
  SourceScopes.Scoped env->SourceScopes.Scoped env'.
Proof.
  intros env env' hr hs c ci hf.
  destruct(SignatureReading.lookup env' env(SignatureReading.symmetric env env' hr)c ci hf)
    as[old[ho[ht hv]]].
  unfold SourceScopes.ConstantScoped;rewrite ht,hv;exact(hs c old ho).
Qed.
End BareRecursorFacts.
Print Assumptions BareRecursorFacts.class_active.
