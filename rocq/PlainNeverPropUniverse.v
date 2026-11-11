(** The no-certificate positive-universe test is evaluated at the actual
    plain-rule universe comparands. Declared-name support identifies that
    evaluation with the frozen recursor valuation; unlisted names are not
    silently treated as equal. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall IotaExecution FormerCheckFacts
  SourceLevelSupport PlainFireUniverse SourceNeverPropMajor.
Import ListNotations.
Unset Implicit Arguments.
Module PlainNeverPropUniverse.
Lemma eval_on:forall l ks,Level_allParamsDefined ks l=true->forall phi psi,
  (forall n,In n ks->phi n=psi n)->Level_eval phi l=Level_eval psi l.
Proof.
  induction l;intros ks hd phi psi he;cbn[Level_allParamsDefined Level_eval]in hd|-*;try reflexivity.
  - rewrite(IHl ks hd phi psi he);reflexivity.
  - apply andb_true_iff in hd as[ha hb];rewrite(IHl1 ks ha phi psi he),(IHl2 ks hb phi psi he);reflexivity.
  - apply andb_true_iff in hd as[ha hb];rewrite(IHl1 ks ha phi psi he),(IHl2 ks hb phi psi he);reflexivity.
  - apply he;exact(proj1(FormerCheckFacts.name_mem_true _ _)hd).
Qed.
Theorem positive:forall env rule ctor T levels former caps sort rcv us args rp phi,
  getAppFn(IotaExecution.piResult(cv_type ctor))=EConst T levels->
  Env_find env T=Some(CIInd former caps)->caps_sortZ caps=InductiveBlocks.zeronessOf sort->
  cv_lparams ctor=cv_lparams former->Level_allParamsDefined(cv_lparams former)sort=true->
  length us=length(cv_lparams rcv)->
  (forall n,In n(cv_lparams former)->In n(cv_lparams rcv))->
  rr_fire rule=FirePlain->rr_k rule=false->
  IotaExecution.iotaCase3 env rule ctor
    (fst(IotaExecution.recFireComparands rule(cv_lparams rcv)us(cv_lparams ctor)args rp))=false->
  Level_eval(Level_substFn phi(cv_lparams rcv)us)sort<>0.
Proof.
  intros env rule ctor T levels former caps sort rcv us args rp phi hh hf hc hl hd hu hnames hfire hk hcase.
  pose proof(SourceNeverPropMajor.positive env rule ctor T levels former caps sort _ phi hh hf hc hk hcase)as hn.
  unfold IotaExecution.recFireComparands in hn;rewrite hfire,hl in hn;cbn[fst]in hn.
  assert(he:Level_eval(UniverseCompare.substFn phi(cv_lparams former)
      (map(fun p=>UniverseCompare.subst(cv_lparams rcv)us(LParam p))(cv_lparams former)))sort=
    Level_eval(Level_substFn phi(cv_lparams rcv)us)sort).
  { apply(eval_on sort(cv_lparams former)hd);intros n hin.
    rewrite SourceLevelSupport.substitutions_agree by(now rewrite length_map||exact hin).
    rewrite PlainFireUniverse.substituted by exact hin.
    apply SourceLevelSupport.substitutions_agree;[symmetry;exact hu|exact(hnames n hin)]. }
  rewrite he in hn;exact hn.
Qed.
End PlainNeverPropUniverse.
Print Assumptions PlainNeverPropUniverse.positive.
