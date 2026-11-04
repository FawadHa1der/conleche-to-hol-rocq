(** The actual temporary recursor-signature environment receives a model
    from the already constructed final graph assignments. Only declaration
    rule metadata changes; no checker run is replayed in another environment. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck SignatureReading.
Import ListNotations.
Unset Implicit Arguments.
Module BareRecursorModel.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Definition bareAt p ms i cvs classes env:=InductiveBlocks.consBlockRecsBare p i
  (map(fun q=>(fst q,majorNumIndices(nth(snd q)ms defaultMajor)))(combine cvs classes))env.
Theorem aligned:forall ops envT envR g recOf cvs classes out,
  classRecsRulesOk ops envT envR g recOf cvs classes=ret out->forall p i find env env',SignatureReading.Related env env'->
  SignatureReading.Related(bareAt p(genClasses g)i cvs classes env)(consBlockRecsT find p i out env').
Proof.
  intros ops envT envR g recOf cvs;induction cvs as[|cv cvs ih];intros[|c classes]out hr p i find env env' he;
    cbn[classRecsRulesOk]in hr.
  - inversion hr;exact he.
  - inversion hr;exact he.
  - inversion hr;exact he.
  - apply bind_ok in hr as[rhs[hrhs hr]];apply bind_ok in hr as[rest[hrest hr]];inversion hr;subst out.
    change(SignatureReading.Related
      (bareAt p(genClasses g)(S i)cvs classes(mkEnv(CIRec cv(InductiveBlocks.majorIdxAt p i)(InductiveBlocks.rulePrefixAt p i)[]::env_consts env)(env_tables env)))
      (consBlockRecsT find p(S i)rest(mkEnv(CIRec cv(InductiveBlocks.majorIdxAt p i)(InductiveBlocks.rulePrefixAt p i)
        (tgtStoredRules find cv(InductiveBlocks.rulePrefixAt p i)(nth c(genClasses g)defaultMajor)rhs)::env_consts env')(env_tables env')))).
    apply(ih classes rest hrest);apply SignatureReading.cons;[exact he|split;reflexivity].
Qed.
Theorem checked:forall ops env envR g recOf cvs classes out p,
  classRecsRulesOk ops env envR g recOf cvs classes=ret out->
  SignatureReading.Related(classFeR p(genClasses g)cvs classes env)(consBlockRecsT(Env_find env)p 0 out env).
Proof. intros;apply(aligned _ _ _ _ _ _ _ _ H);apply SignatureReading.reflexive. Qed.
Section Model.
Context{V:Type}{ST:SetTheory V}.
Definition installed:forall ops env envR g recOf cvs classes out p,
  classRecsRulesOk ops env envR g recOf cvs classes=ret out->
  EnvModel(consBlockRecsT(Env_find env)p 0 out env)->EnvModel(classFeR p(genClasses g)cvs classes env).
Proof.
  intros ops env envR g recOf cvs classes out p hr m;exact(SignatureReading.model _ _
    (SignatureReading.symmetric _ _(checked _ _ _ _ _ _ _ _ _ hr))m).
Defined.
Theorem installed_value:forall ops env envR g recOf cvs classes out p hr m,
  em_cval(installed ops env envR g recOf cvs classes out p hr m)=em_cval m.
Proof. reflexivity. Qed.
End Model.
End BareRecursorModel.
Print Assumptions BareRecursorModel.installed.
