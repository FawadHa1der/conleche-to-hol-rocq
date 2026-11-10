(** Actual former/constructor insertion is a fresh batch. These facts are
    independent of semantic model construction and support deferred reads. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall FormerCheckFacts ConstructorGroupFacts CtorCheckFacts
  SourceBasisStage SourceEnvironmentPrefix SourceGeneralPrefix SourceFreshBatch.
Import ListNotations.
Unset Implicit Arguments.
Module BlockInstallGeometry.
Import BlockInstallation.
Module B:=InductiveBlocks.
Module F:=SourceFreshBatch.
Module G:=SourceGeneralPrefix.
Fixpoint formerInfos p rec cvs i:=match cvs with[]=>[]|cv::rest=>CIInd cv(B.blockCapsAt p i rec)::formerInfos p rec rest(S i)end.
Lemma former_names:forall cvs p rec i,map ci_name(formerInfos p rec cvs i)=map cv_name cvs.
Proof. induction cvs;intros;cbn[formerInfos map ci_name toConstantVal];[reflexivity|rewrite IHcvs;reflexivity]. Qed.
Lemma former_install:forall cvs p rec i env,B.consBlockInds p rec cvs i env=SourceBasisStage.installed env(formerInfos p rec cvs i).
Proof. induction cvs;intros;cbn[B.consBlockInds formerInfos SourceBasisStage.installed];[reflexivity|apply IHcvs]. Qed.
Lemma former_in:forall cvs p rec i ci,In ci(formerInfos p rec cvs i)->exists cv,In cv cvs/\ci_name ci=cv_name cv.
Proof.
  induction cvs;intros p rec i ci hi;[contradiction|];cbn[formerInfos]in hi.
  destruct hi as[<-|hi];[exists a;split;[left;reflexivity|reflexivity]|].
  destruct(IHcvs _ _ _ _ hi)as[cv[hc hn]];exists cv;split;[right;exact hc|exact hn].
Qed.
Theorem formers:forall ops env raw rec env1 cvs p,Name_nodup(B.memberNames raw)=true->
  checkBlockInds ops env raw rec=ret(env1,(cvs,p))->G.Extends env env1/\(SourceEnvironmentPrefix.Unique env->SourceEnvironmentPrefix.Unique env1).
Proof.
  intros ops env raw rec env1 cvs p hu hr.
  destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ hr)as[hn[hmem[hnp hi]]].
  assert(fresh:F.Fresh env(formerInfos p rec cvs 0)).
  { split;[rewrite former_names,hn;apply FormerCheckFacts.name_nodup_true;exact hu|].
    intros ci hc;destruct(former_in _ _ _ _ _ hc)as[cv[hcv hname]];rewrite hname;apply In_nth_error in hcv as[j hj].
    destruct(hi j cv hj)as[ms[hm[ht hs]]].
    exact(proj1(checkConstantVal_inv _ _ _(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ ht)))))). }
  destruct(FormerCheckFacts.checkBlockInds_runs _ _ _ _ _ _ _ hr)as[ms[rest[cv[u[qs[hms[ht[hqs[ha[hc[hp he]]]]]]]]]]].
  rewrite he,former_install;apply F.geometry;exact fresh.
Qed.
Definition ctorInfos np css:=map(fun ca=>CICtor(fst ca)np(snd ca))(concat css).
Lemma installed_append:forall xs ys env,SourceBasisStage.installed env(xs++ys)=
  SourceBasisStage.installed(SourceBasisStage.installed env xs)ys.
Proof. induction xs;intros;cbn[app SourceBasisStage.installed];[reflexivity|apply IHxs]. Qed.
Lemma sum_install:forall cs np env,B.consSumCtors np cs env=
  SourceBasisStage.installed env(map(fun ca=>CICtor(fst ca)np(snd ca))cs).
Proof. induction cs as[|[cv nf]cs ih];intros;cbn[B.consSumCtors map SourceBasisStage.installed fst snd];[reflexivity|apply ih]. Qed.
Lemma constructors_install:forall css np env,B.consBlockCtors np css env=SourceBasisStage.installed env(ctorInfos np css).
Proof.
  induction css;intros;[reflexivity|cbn[B.consBlockCtors];rewrite IHcss,sum_install;unfold ctorInfos;cbn[concat];rewrite map_app,installed_append;reflexivity].
Qed.
Lemma sum_fresh:forall ops env0 env t lps np ni u prop large cvTa cs out sorts,
  checkSumCtors ops env0 env t lps np ni u prop large cvTa cs=ret(out,sorts)->
  forall cv nf,In(cv,nf)out->Env_find env(cv_name cv)=None.
Proof.
  intros ops env0 env t lps np ni u prop large cvTa cs out sorts hr cv nf hi.
  destruct(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr)as[he hitems];subst out.
  apply In_nth_error in hi as[j hj];destruct(hitems j cv nf hj)as[us[hu hc]].
  exact(proj1(checkConstantVal_inv _ _ _(proj1(proj2(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc))))).
Qed.
Lemma constructors_fresh:forall ops env0 env p members css sorts,
  checkBlockCtors ops env0 env p members=ret(css,sorts)->forall cv nf,In(cv,nf)(concat css)->Env_find env(cv_name cv)=None.
Proof.
  intros ops env0 env p members;induction members as[|[ms former]members ih];intros css sorts hr cv nf hi.
  - inversion hr;subst;contradiction.
  - cbn[checkBlockCtors]in hr;apply bind_ok in hr as[[cs us][hc hr]];apply bind_ok in hr as[[rest rs][ht hr]].
    inversion hr;subst css;cbn[concat]in hi;apply in_app_or in hi as[hi|hi];[eapply sum_fresh;[exact hc|exact hi]|exact(ih _ _ ht cv nf hi)].
Qed.
Theorem constructors:forall ops env0 env p members css sorts,
  Name_nodup(map(fun ca=>cv_name(fst ca))(concat css))=true->
  checkBlockCtors ops env0 env p members=ret(css,sorts)->
  G.Extends env(B.consBlockCtors(B.bs_nP p)css env)/\
  (SourceEnvironmentPrefix.Unique env->SourceEnvironmentPrefix.Unique(B.consBlockCtors(B.bs_nP p)css env)).
Proof.
  intros ops env0 env p members css sorts hu hr;rewrite constructors_install;apply F.geometry;split.
  - unfold ctorInfos;rewrite map_map;apply FormerCheckFacts.name_nodup_true;exact hu.
  - intros ci hi;unfold ctorInfos in hi;apply in_map_iff in hi as[[cv nf][<- hi]];cbn[ci_name toConstantVal fst snd].
    exact(constructors_fresh _ _ _ _ _ _ _ hr cv nf hi).
Qed.
End BlockInstallGeometry.
Print Assumptions BlockInstallGeometry.formers.
Print Assumptions BlockInstallGeometry.constructors.
