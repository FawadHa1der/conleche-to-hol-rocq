(** Actual constructor checks and a concrete carrier presentation imply
    the generated projection typing law in the final extended model.
    The Prop and positive cases are discharged from actual field guards;
    no nonpoint receiver or field-agreement contract is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockTail BlockPositivity MajorPreparation HoleMono CtorReturn CtorCheckFacts IndexedCtor
  SourceClaims SourceDeclaration SourceFrame SourceModelExtension SourceProjectionReading
  SourceRawTelescope SourceRawTelescopeGrowth SourceProjectionPayload SourceProjectionInjection SourceProjectionFieldPoints
  SourcePreservingLevels.
Import ListNotations BlockInstallation UniformBlockInstall BlockPositivity.
Unset Implicit Arguments.
Module SourceProjectionConstructor.
Module B:=InductiveBlocks.
Module HM:=HoleMonotonicity.
Section Projection.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ops:CheckerOps)(next:Env)(nextval:Name->(Name->nat)->V).
Local Abbreviation cval:=(em_cval model).
Hypothesis extension:SourceModelExtension.Holds env cval next nextval.
Hypothesis congruent:forall c phi psi,(forall n,phi n=psi n)->nextval c phi=nextval c psi.
Hypothesis infer:forall phi d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis sort:forall phi d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Theorem typed:forall env0 name lps np ni resSort large cv nf former out sorts,
  checkSumCtor ops env0 env name lps np ni resSort(B.levelIsProp resSort)large cv nf former=ret(out,sorts)->
  forall pds pbody fs leaf,B.stripPis np(cv_type cv)=Some(pds,pbody)->B.stripPis nf pbody=Some(fs,leaf)->
  forall bodies,structProjBodies name np nf(cv_type cv)=Some bodies->
  (forall j,j<nf->exists entry,Env_findProj next name j=Some entry)->forall i body us,
  i<nf->nth_error bodies i=Some body->
  MajorPreparation.entryFireOk(ProjTable_entry(mkProjTable name lps np(cv_name cv)nf resSort bodies
    (structProjGuards(cv_type cv)np nf sorts))i)us=true->
  forall phi base ps xs tag major rho,let psi:=UniverseCompare.substFn phi lps us in
  HM.SpineFit cval env psi base pds ps->HM.SpineFit cval env psi(HM.consList ps base)fs xs->
  major=IndexedConstructors.injection C M(Level_eval psi resSort)tag xs->
  WellDenoted nextval next phi(SourceProjectionReading.bodyFrame ps major rho)(instantiateLevels lps us body) /\
  IsTy(interp nextval next phi(SourceProjectionReading.bodyFrame ps major rho)(instantiateLevels lps us body)) /\
  field(S i)major ∈ˢ interp nextval next phi(SourceProjectionReading.bodyFrame ps major rho)(instantiateLevels lps us body).
Proof.
  intros env0 name lps np ni resSort large cv nf former out sorts hc pds pbody fs leaf hp hf bodies hr visible i body us
    hi hbody hfire phi base ps xs tag major rho psi hpfit hfit hmajor.
  rewrite(SourcePreservingLevels.denotation nextval next congruent phi lps us body _),
    !(SourcePreservingLevels.value nextval next congruent phi lps us body _).
  pose proof(proj1(proj2(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc)))as hchecked.
  destruct(SourceDeclaration.checked_scope _ _ _ hchecked)as[hlps[hno hbound]].
  pose proof(SourceRawTelescope.constructor cval env psi np nf(cv_type cv)pds pbody fs leaf base ps hp hf
    (proj1(SourceDeclaration.closed_type_sound env model ops(fun ph=>infer ph 0)(fun ph=>sort ph 0)cv hchecked psi base))hpfit)as hgood.
  assert(hps:length ps=np).
  { pose proof(ConstructorReturnReading.spineFit_length V ST cval env psi _ _ _ hpfit)as hn.
    rewrite(proj1(B.stripPis_rebuild _ _ _ _ hp))in hn;exact hn. }
  assert(hfs:length fs=nf)by exact(proj1(B.stripPis_rebuild _ _ _ _ hf)).
  assert(hxs:length xs=nf).
  { pose proof(ConstructorReturnReading.spineFit_length V ST cval env psi _ _ _ hfit)as hn;rewrite hfs in hn;exact hn. }
  assert(hprojection:forall j,j<nf->(j=i\/j<i /\structUsedLater(cv_type cv)np j=true)->field(S j)major=nth j xs pt).
  { intros j hj hrel;rewrite hmajor;apply(SourceProjectionInjection.field C M H _ tag xs j);[lia|intro hz].
    exact(SourceProjectionFieldPoints.selected C M H env model ops infer sort env0 name lps np ni resSort large cv nf former out sorts
      hc pds pbody fs leaf hp hf bodies i us hi hfire phi base ps xs hpfit hfit hz j hj hrel). }
  apply(SourceProjectionPayload.selected nextval next psi name np nf(cv_type cv)bodies pds pbody fs leaf hr hp hf hno
    ltac:(apply(proj2(SourceFrame.bounded_spec(cv_type cv)0));lia)visible ps major rho base xs i
    (nth i fs(ESort LZero))(nth i xs pt)body hps
    (SourceRawTelescopeGrowth.good env cval next nextval extension psi fs _ hgood)
    (SourceRawTelescopeGrowth.fit env cval next nextval extension psi fs _ hgood xs hfit)
    ltac:(apply nth_error_nth';lia)ltac:(apply nth_error_nth';lia)hbody).
  - apply hprojection;[exact hi|left;reflexivity].
  - intros j hj hu;symmetry;apply hprojection;[lia|right;split;assumption].
Qed.
End Projection.
End SourceProjectionConstructor.
Print Assumptions SourceProjectionConstructor.typed.
