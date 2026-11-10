(** The constructor return shape used by case-three firing is recovered
    from actual constructor acceptance, at the runtime universe arguments.
    Its parameter prefix is exactly the certified constructor arguments;
    its remaining argument count is the accepted number of indices. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity IotaExecution
  CtorCheckFacts FormerCheckFacts PropReadLevels ConstructorResidualSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructorResidual.
Import BlockInstallation BlockPositivity.
Module B:=InductiveBlocks.
Module U:=UniverseCompare.
Lemma strip_levels:forall n T fs body ks us,
  B.stripPis n T=Some(fs,body)->
  B.stripPis n(instantiateLevels ks us T)=
    Some(map(instantiateLevels ks us)fs,instantiateLevels ks us body).
Proof.
  induction n;intros T fs body ks us hs;cbn[B.stripPis]in hs.
  - inversion hs;reflexivity.
  - destruct T;try discriminate;destruct(B.stripPis n T2)as[[ds tail]|]eqn:ht;try discriminate.
    inversion hs;subst;cbn[instantiateLevels B.stripPis];rewrite(IHn T2 ds body ks us ht);reflexivity.
Qed.
Lemma parameters_levels:forall ks us nf np,
  map(instantiateLevels ks us)(structPsAt nf np)=structPsAt nf np.
Proof. intros;unfold structPsAt;rewrite map_map;reflexivity. Qed.
Lemma level_arguments:forall ks us,NoDup ks->length us=length ks->
  map(U.subst ks us)(map LParam ks)=us.
Proof.
  induction ks as[|k ks ih];intros[|u us]hu hl;try discriminate;[reflexivity|].
  inversion hu as[|? ? hk hks];subst.
  cbn[map U.subst U.substGo];rewrite Name_eqb_refl;f_equal.
  transitivity(map(U.subst ks us)(map LParam ks));[|apply ih;[exact hks|cbn in hl;lia]].
  rewrite !map_map;apply map_ext_in;intros n hn;cbn[U.subst].
  destruct(Name_eqb k n)eqn:he;[apply Name_eqb_eq in he;subst;contradiction|cbn[U.substGo];rewrite he;reflexivity].
Qed.
Theorem result:forall ops env0 env name lps np ni sort prop large cv nf cvTa out sorts,
  checkSumCtor ops env0 env name lps np ni sort prop large cv nf cvTa=ret(out,sorts)->
  cv_lparams cv=lps->forall us args residual,
  length us=length lps->length args=np+nf->Forall(fun a=>bvarBound a=0)args->
  IotaExecution.piResidual(instantiateLevels(cv_lparams cv)us(cv_type cv))args=Some residual->
  getAppFn residual=EConst name us /\length(getAppArgs residual)=np+ni /\
  firstn np(getAppArgs residual)=firstn np args /\length(skipn np(getAppArgs residual))=ni.
Proof.
  intros ops env0 env name lps np ni sort prop large cv nf cvTa out sorts hc hlps us args residual hu ha hb hr.
  destruct(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc)
    as[he[hchecked[bs[body[pfvs[ptail[tfvs[ttail[fvs[rest[hs[hh[hlen[hp more]]]]]]]]]]]]]].
  assert(hunique:NoDup lps).
  { rewrite <-hlps;apply FormerCheckFacts.name_nodup_true.
    exact(proj1(proj2(proj2(checkConstantVal_inv _ _ _ hchecked)))). }
  rewrite hlps in hr.
  apply(ConstructorResidualSyntax.result(instantiateLevels lps us(cv_type cv))args
    (map(instantiateLevels lps us)bs)(instantiateLevels lps us body)residual name us np nf ni ha hb).
  - exact(strip_levels _ _ _ _ _ _ hs).
  - rewrite PropReadLevels.head,hh;cbn[instantiateLevels];rewrite(level_arguments lps us hunique hu);reflexivity.
  - rewrite PropReadLevels.args,length_map;exact hlen.
  - rewrite PropReadLevels.args,firstn_map,hp;apply parameters_levels.
  - exact hr.
Qed.
End SourceConstructorResidual.
Print Assumptions SourceConstructorResidual.result.
