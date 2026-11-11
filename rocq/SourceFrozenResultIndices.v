(** Runtime residual indices read in the original constructor model.
    Actual full telescope certificates supply the well-denotation needed
    for model extension. Universe agreement is needed only on the declared
    constructor parameters; no injectivity of an applied former is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics LevelCompare BlockParts BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping FlatPosMono HoleMono SpineModel SourceFrame SourceConstants
  SourceModelExtension SourceLevelSupport SourceConstructorResidual PropReadLevels
  SourceRuntimeResultIndices ParameterReading ParameterResultReading DeclaredCrestReading IotaExecution.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFrozenResultIndices.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Module B:=InductiveBlocks.
Lemma declared_leaf:forall n T fs body ks,
  B.stripPis n T=Some(fs,body)->allLevelParamsDefined ks T=true->
  allLevelParamsDefined ks body=true.
Proof.
  induction n;intros T fs body ks hs hd.
  - cbn[B.stripPis]in hs;inversion hs;subst;exact hd.
  - destruct T;try discriminate;cbn[B.stripPis]in hs.
    destruct(B.stripPis n T2)as[[ds tail]|]eqn:ht;try discriminate.
    inversion hs;subst;cbn[allLevelParamsDefined]in hd;apply Bool.andb_true_iff in hd.
    exact(IHn T2 ds body ks ht(proj2 hd)).
Qed.
Lemma declared_args:forall e ks,allLevelParamsDefined ks e=true->
  forall a,In a(getAppArgs e)->allLevelParamsDefined ks a=true.
Proof.
  induction e;intros ks hd a ha;try contradiction.
  cbn[allLevelParamsDefined]in hd;apply Bool.andb_true_iff in hd.
  cbn[getAppArgs]in ha;apply in_app_or in ha;destruct ha as[ha|[<-|ha]];
    [exact(IHe1 ks(proj1 hd)a ha)|exact(proj2 hd)|contradiction].
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(source:Env)(old:EnvModel source)(next:Env)(model:EnvModel next).
Local Abbreviation oldval:=(em_cval old).
Local Abbreviation cval:=(em_cval model).
Hypothesis extension:SourceModelExtension.Holds source oldval next cval.
Lemma fitted_leaf:forall n T fs body,
  B.stripPis n T=Some(fs,body)->forall psi rho xs rest,length xs=n->
  WellDenoted oldval source psi rho T->SpineModel.TeleFit oldval source psi rho T xs rest->
  WellDenoted oldval source psi(HoleMonotonicity.consList xs rho)body.
Proof.
  induction n;intros T fs body hs psi rho xs rest hx hw hf.
  - destruct xs;try discriminate;cbn[B.stripPis]in hs;inversion hs;subst;exact hw.
  - destruct T;try discriminate;cbn[B.stripPis]in hs.
    destruct(B.stripPis n T2)as[[ds tail]|]eqn:ht;try discriminate.
    inversion hs;subst fs tail;destruct xs as[|x xs];try discriminate.
    inversion hf as[|rho' A E a args rem ha hfit];subst.
    cbn[WellDenoted]in hw;destruct hw as[hwA[hA[hwB hB]]].
    exact(IHn T2 ds body ht psi(push x rho)xs rest ltac:(cbn in hx;lia)(hwB x ha)hfit).
Qed.
Theorem reading:forall theta psi ks us T args fs body residual d name levels np rho,
  (forall a,In a args->Scoped d a)->hasFvar T=false->bvarBound T=0->
  allLevelParamsDefined ks T=true->length us=length ks->
  (forall n,In n ks->Level_substFn theta ks us n=psi n)->
  B.stripPis(length args)T=Some(fs,body)->getAppFn body=EConst name levels->
  IotaExecution.piResidual(instantiateLevels ks us T)args=Some residual->
  WellDenoted oldval source psi rho T->
  forall rest,SpineModel.TeleFit oldval source psi rho T
    (map(fun a=>interp cval next theta rho(readAt d a))args)rest->
  map(fun a=>interp cval next theta rho(readAt d a))(skipn np(getAppArgs residual))=
  map(interp oldval source psi(HoleMonotonicity.consList
    (map(fun a=>interp cval next theta rho(readAt d a))args)rho))(skipn np(getAppArgs body)).
Proof.
  intros theta psi ks us T args fs body residual d name levels np rho hargs hf hb hd hu hag hs hh hr hw rest hfit.
  destruct(SourceConstants.inst_closed ks us T hu(conj hd(conj hf hb)))as[hif hib].
  assert(hir:fvarRange(instantiateLevels ks us T)=0).
  { pose proof(SourceFrame.wscoped_range _ 0(SourceConstants.closed_scoped _ 0 hif));lia. }
  pose proof(SourceRuntimeResultIndices.reading cval next theta(instantiateLevels ks us T)args
    (map(instantiateLevels ks us)fs)(instantiateLevels ks us body)residual d name
    (map(UniverseCompare.subst ks us)levels)np hargs hir hib
    (SourceConstructorResidual.strip_levels _ _ _ _ _ _ hs)
    ltac:(rewrite PropReadLevels.head,hh;reflexivity)hr rho)as hread.
  rewrite hread,PropReadLevels.args,skipn_map,map_map.
  assert(hbody:WellDenoted oldval source psi
    (HoleMonotonicity.consList(map(fun a=>interp cval next theta rho(readAt d a))args)rho)body).
  { exact(fitted_leaf _ _ _ _ hs psi rho _ rest ltac:(rewrite length_map;reflexivity)hw hfit). }
  rewrite <-(mkAppN_getApp body)in hbody.
  pose proof(proj1(proj2(SpineModel.wellDenoted_spine_inv oldval source psi _ _ _ hbody)))as hwdargs.
  apply map_ext_in;intros a ha.
  assert(hain:In a(getAppArgs body)).
  { rewrite <-(firstn_skipn np(getAppArgs body));apply in_or_app;right;exact ha. }
  pose proof(declared_args body ks(declared_leaf _ _ _ _ _ hs hd)a hain)as hda.
  rewrite OpenSyntaxFacts.instantiateLevels_defined by(assumption||symmetry;assumption).
  rewrite(interp_instL cval(em_cval_congr model)),(SourceLevelSupport.reading next model ks a
    (Level_substFn theta ks us)psi _ hda hag).
  exact(proj1(SourceModelExtension.denotation source oldval next cval extension a psi _
    (proj1(Forall_forall _ _)hwdargs a hain))).
Qed.
End Reading.
End SourceFrozenResultIndices.
Print Assumptions SourceFrozenResultIndices.reading.
