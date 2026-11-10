(** The executed constructor and selected projection guard force the
    selected field and every relevant predecessor to the proof point
    whenever the receiver's universe evaluates to zero. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockTail BlockPositivity MajorPreparation HoleMono CtorReturn CtorCheckFacts
  SourceClaims SourceDeclaration SourceRawTelescope SourceRawFieldSorts SourceProjectionZeroGuards.
Import ListNotations BlockInstallation UniformBlockInstall BlockPositivity.
Unset Implicit Arguments.
Module SourceProjectionFieldPoints.
Module B:=InductiveBlocks.
Module HM:=HoleMonotonicity.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ops:CheckerOps).
Local Abbreviation cval:=(em_cval model).
Hypothesis infer:forall phi d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis sort:forall phi d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Theorem selected:forall env0 name lps np ni resSort large cv nf former out sorts,
  checkSumCtor ops env0 env name lps np ni resSort(B.levelIsProp resSort)large cv nf former=ret(out,sorts)->
  forall pds pbody fs leaf,B.stripPis np(cv_type cv)=Some(pds,pbody)->B.stripPis nf pbody=Some(fs,leaf)->
  forall bodies i us,i<nf->
  MajorPreparation.entryFireOk(ProjTable_entry(mkProjTable name lps np(cv_name cv)nf resSort bodies
    (structProjGuards(cv_type cv)np nf sorts))i)us=true->
  forall phi base ps xs,let psi:=UniverseCompare.substFn phi lps us in
  HM.SpineFit cval env psi base pds ps->HM.SpineFit cval env psi(HM.consList ps base)fs xs->
  Level_eval psi resSort=0->forall j,j<nf->(j=i\/j<i /\structUsedLater(cv_type cv)np j=true)->nth j xs pt=pt.
Proof.
  intros env0 name lps np ni resSort large cv nf former out sorts hc pds pbody fs leaf hp hf bodies i us hi hfire
    phi base ps xs psi hpfit hfit hz j hj relevant.
  destruct(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc)as[he[hchecked hex]].
  destruct hex as[ds[z[pfvs[body[qs[tail[vs[rest[hs[hh[har[hprefix hmore]]]]]]]]]]]].
  destruct hmore as[hps[hqs[hcmp[hvs[hret[hresolve[hiresolve hfields]]]]]]].
  destruct(SourceProjectionZeroGuards.selected ops env large resSort np vs(skipn np(getAppArgs rest))nf sorts hfields
    name(cv_name cv)lps(cv_type cv)bodies i us hi hfire phi hz)as[hcurrent hprior].
  assert(hzero:Level_eval psi(nth j sorts LZero)=0).
  { destruct relevant as[->|[hji hu]];[exact hcurrent|exact(hprior j hji hu)]. }
  pose proof(SourceRawFieldSorts.checked C M H env model ops infer sort env0 name lps np ni resSort
    (B.levelIsProp resSort)large cv nf former out sorts hc pds pbody fs leaf hp hf psi base ps xs hpfit hfit j hj)as hgrade.
  pose proof(SourceRawTelescope.constructor cval env psi np nf(cv_type cv)pds pbody fs leaf base ps hp hf
    (proj1(SourceDeclaration.closed_type_sound env model ops(fun ph=>infer ph 0)(fun ph=>sort ph 0)cv hchecked psi base))hpfit)as hgood.
  assert(hfs:length fs=nf)by exact(proj1(B.stripPis_rebuild _ _ _ _ hf)).
  assert(hxs:length xs=nf).
  { pose proof(ConstructorReturnReading.spineFit_length V ST cval env psi _ _ _ hfit)as hlen;rewrite hfs in hlen;exact hlen. }
  pose proof(SourceRawTelescope.selected cval env psi fs(HM.consList ps base)xs hgood hfit j
    (nth j fs(ESort LZero))(nth j xs pt)ltac:(apply nth_error_nth';lia)ltac:(apply nth_error_nth';lia))as[hw[ht hm]].
  rewrite hzero in hgrade;exact(eq_pt_of_mem_univ_zero(proj1(mem_typeU_zero _)hgrade)hm).
Qed.
End Reading.
End SourceProjectionFieldPoints.
Print Assumptions SourceProjectionFieldPoints.selected.
