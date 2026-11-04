(** Actual standard-axiom recognition supplies the stored declarations
    used by their constructive model proofs. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Primitive SetTheory Syntax Denotes Semantics EnvExtend EnvironmentGrowth
  BasisSyntax BlockInstall CoreReduction SourceKnot SourceAxiomPins SourcePropextModel SourceChoiceModel SourceAxiomSemantic.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePinnedAxioms.
Import BlockInstallation CoreReduction.
Module A:=SourceAxiomPins.
Theorem propext_pins : forall env cv,cv_name cv=A.propextName ->A.stdAxiomOk env cv=true ->
  cv=A.propextA /\Env_find env eqName=Some BasisSyntax.eqRaw /\
  exists caps rules,Env_find env A.iffName=Some(CIInd(toConstantVal A.iffA)caps) /\
    Env_find env A.iffIntroName=Some A.iffIntroA /\
    Env_find env A.iffRecName=Some(CIRec(toConstantVal A.iffRecA)4 4 rules).
Proof.
  intros env cv hn hp;unfold A.stdAxiomOk in hp;rewrite hn,Name_eqb_refl in hp.
  apply andb_true_iff in hp as[hp hcv];apply A.matchesPin_spec in hcv;split;[exact hcv|].
  apply andb_true_iff in hp as[hp hr];apply andb_true_iff in hp as[hp hi];apply andb_true_iff in hp as[he hf].
  split;[apply A.eq_present;exact he|].
  destruct(Env_find env A.iffName)as[ci|]eqn:hiff;[destruct ci|];try discriminate.
  apply A.matchesPin_spec in hf;subst val.
  destruct(Env_find env A.iffIntroName)as[ci|]eqn:hintro;[destruct ci|];try discriminate.
  destruct numParams as[|[|[|np]]],numFields as[|[|[|nf]]];try discriminate.
  apply A.matchesPin_spec in hi;subst val.
  destruct(Env_find env A.iffRecName)as[ci|]eqn:hrec;[destruct ci|];try discriminate.
  destruct majorIdx as[|[|[|[|[|mi]]]]],rulePrefix as[|[|[|[|[|pa]]]]];try discriminate.
  apply A.matchesPin_spec in hr;subst val;exists caps,rules;auto.
Qed.
Theorem choice_pins : forall env cv,cv_name cv=A.choiceName ->A.stdAxiomOk env cv=true ->
  cv=A.choiceA /\exists caps rules,
    Env_find env A.nonemptyName=Some(CIInd(toConstantVal A.nonemptyA)caps) /\
    Env_find env A.nonemptyIntroName=Some A.nonemptyIntroA /\
    Env_find env A.nonemptyRecName=Some(CIRec(toConstantVal A.nonemptyRecA)3 3 rules).
Proof.
  intros env cv hn hp;unfold A.stdAxiomOk in hp;rewrite hn in hp.
  assert(hne:Name_eqb A.choiceName A.propextName=false)by reflexivity.
  rewrite hne,Name_eqb_refl in hp;apply andb_true_iff in hp as[hp hcv];apply A.matchesPin_spec in hcv.
  split;[exact hcv|];apply andb_true_iff in hp as[hp hr];apply andb_true_iff in hp as[hf hi].
  destruct(Env_find env A.nonemptyName)as[ci|]eqn:hfind;[destruct ci|];try discriminate.
  apply A.matchesPin_spec in hf;subst val.
  destruct(Env_find env A.nonemptyIntroName)as[ci|]eqn:hintro;[destruct ci|];try discriminate.
  destruct numParams as[|[|np]],numFields as[|[|nf]];try discriminate.
  apply A.matchesPin_spec in hi;subst val.
  destruct(Env_find env A.nonemptyRecName)as[ci|]eqn:hrec;[destruct ci|];try discriminate.
  destruct majorIdx as[|[|[|[|mi]]]],rulePrefix as[|[|[|[|pa]]]];try discriminate.
  apply A.matchesPin_spec in hr;subst val;exists caps,rules;auto.
Qed.
Section Models.
Context{V:Type} `{ST:SetTheory V}.
Variables(env:Env)(m:EnvModel env)(r:Calls)(calls:forall phi,SourceKnot.Sound env m phi r).
Definition propext : forall header,cv_name header=A.propextName ->A.stdAxiomOk env header=true ->
  checkConstantVal(checkerOps r)env header=ret tt ->
  {out:EnvModel(mkEnv(CIAxiom header::env_consts env)(env_tables env)) &
    EnvironmentGrowth.Grows env(em_cval m)(mkEnv(CIAxiom header::env_consts env)(env_tables env))(em_cval out)}.
Proof.
  intros header hn hp hc.
  apply(SourceAxiomSemantic.install env m r calls header(fun _=>pt));[intros;reflexivity|exact hc|].
  destruct(propext_pins env header hn hp)as[-> [he[caps[rules[hf[hi hr]]]]]].
  intros phi rho;exact(SourcePropextModel.member env m rules hi hr he phi rho).
Defined.
Definition choice : forall(M:Primitive.Meta V)header,cv_name header=A.choiceName ->A.stdAxiomOk env header=true ->
  checkConstantVal(checkerOps r)env header=ret tt ->
  {out:EnvModel(mkEnv(CIAxiom header::env_consts env)(env_tables env)) &
    EnvironmentGrowth.Grows env(em_cval m)(mkEnv(CIAxiom header::env_consts env)(env_tables env))(em_cval out)}.
Proof.
  intros M header hn hp hc.
  apply(SourceAxiomSemantic.install env m r calls header(SourceChoiceModel.value M env m)).
  - exact(SourceChoiceModel.congr M env m).
  - exact hc.
  - destruct(choice_pins env header hn hp)as[-> [caps[rules[hf[hi hr]]]]].
    intros phi rho;exact(SourceChoiceModel.member M env m rules hi hr phi rho).
Defined.
Definition standard : forall(M:Primitive.Meta V)header,A.stdAxiomOk env header=true ->
  checkConstantVal(checkerOps r)env header=ret tt ->
  {out:EnvModel(mkEnv(CIAxiom header::env_consts env)(env_tables env)) &
    EnvironmentGrowth.Grows env(em_cval m)(mkEnv(CIAxiom header::env_consts env)(env_tables env))(em_cval out)}.
Proof.
  intros M header hp hc;destruct(Name_eqb(cv_name header)A.propextName)eqn:hn.
  - apply Name_eqb_eq in hn;exact(propext header hn hp hc).
  - assert(hchoice:cv_name header=A.choiceName).
    { destruct(A.accepted_type env header hp)as[he|he];rewrite he in *;[discriminate|reflexivity]. }
    exact(choice M header hchoice hp hc).
Defined.
End Models.
End SourcePinnedAxioms.
Print Assumptions SourcePinnedAxioms.propext.
Print Assumptions SourcePinnedAxioms.choice.
Print Assumptions SourcePinnedAxioms.standard.
