(** Actual general blocks preserve every reserved basis lookup and cannot
    introduce an axiom or ordinary definition. These are consequences of
    executed name checks and the exact installed constant constructors. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax Semantics EnvExtend BlockParts BlockInstall BlockPositivity BlockTail
  BlockRecursor BlockRecCheck FormerCheckFacts ConstructorGroupFacts CtorCheckFacts
  BlockInstallGeometry BlockRecursorGeometry BlockRecursorFacts RecursorBatchFacts SourceRecursorWitness
  SourceBasisStage SourceBasisPreservation SourceOrdinaryShape TemporaryBasisFacts TemporarySyntaxScopes SourceTableModel.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBlockConservative.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Module B:=InductiveBlocks.
Definition Reserved env next:=forall n,Name_mem n reservedBasisNames=true->Env_find next n=Env_find env n.
Definition OrdinaryBack env next:=forall n ci,SourceOrdinaryShape.dataInfo ci=false->
  Env_find next n=Some ci->Env_find env n=Some ci.
Lemma batch_reserved:forall ds env,(forall ci,In ci ds->Name_mem(ci_name ci)reservedBasisNames=false)->
  Reserved env(SourceBasisStage.installed env ds).
Proof.
  intros ds env hn n hr;apply SourceBasisPreservation.installed_outside.
  intros ci hi he;pose proof(hn ci hi)as hc;rewrite he,hr in hc;discriminate.
Qed.
Lemma batch_back:forall ds env,(forall ci,In ci ds->SourceOrdinaryShape.dataInfo ci=true)->
  OrdinaryBack env(SourceBasisStage.installed env ds).
Proof.
  intros ds env hd n ci hn hf;destruct(SourceBasisPreservation.installed_inv ds env n ci hf)as[hi|ho].
  - rewrite(hd ci hi)in hn;discriminate.
  - exact ho.
Qed.
Lemma former_data:forall cvs p rec i ci,In ci(BlockInstallGeometry.formerInfos p rec cvs i)->
  SourceOrdinaryShape.dataInfo ci=true.
Proof.
  induction cvs;intros p rec i ci hi;[contradiction|];cbn[BlockInstallGeometry.formerInfos]in hi.
  destruct hi as[<-|hi];[reflexivity|exact(IHcvs _ _ _ _ hi)].
Qed.
Lemma former_back:forall ops env raw rec env1 cvs p,
  checkBlockInds ops env raw rec=ret(env1,(cvs,p))->OrdinaryBack env env1.
Proof.
  intros ops env raw rec env1 cvs p hr;rewrite(TemporarySyntaxScopes.output _ _ _ _ _ _ _ hr),BlockInstallGeometry.former_install.
  apply batch_back;intros; eapply former_data;eassumption.
Qed.
Lemma sum_unreserved:forall ops env0 env t lps np ni u prop large cvTa cs out sorts,
  checkSumCtors ops env0 env t lps np ni u prop large cvTa cs=ret(out,sorts)->
  forall cv nf,In(cv,nf)out->Name_mem(cv_name cv)reservedBasisNames=false.
Proof.
  intros ops env0 env t lps np ni u prop large cvTa cs out sorts hr cv nf hi.
  destruct(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr)as[he hitems];subst out.
  apply In_nth_error in hi as[j hj];destruct(hitems j cv nf hj)as[us[hu hc]].
  exact(proj1(proj2(checkConstantVal_inv _ _ _(proj1(proj2(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc)))))).
Qed.
Lemma constructor_unreserved:forall ops env0 env p members css sorts,
  checkBlockCtors ops env0 env p members=ret(css,sorts)->forall cv nf,
  In(cv,nf)(concat css)->Name_mem(cv_name cv)reservedBasisNames=false.
Proof.
  intros ops env0 env p members;induction members as[|[ms former]members ih];intros css sorts hr cv nf hi.
  - inversion hr;subst;contradiction.
  - cbn[checkBlockCtors]in hr;apply bind_ok in hr as[[cs us][hc hr]];apply bind_ok in hr as[[rest rs][ht hr]].
    inversion hr;subst css;cbn[concat]in hi;apply in_app_or in hi as[hi|hi];
      [eapply sum_unreserved;[exact hc|exact hi]|exact(ih _ _ ht cv nf hi)].
Qed.
Lemma constructor_reserved:forall ops env0 env p members css sorts,
  checkBlockCtors ops env0 env p members=ret(css,sorts)->Reserved env(B.consBlockCtors(B.bs_nP p)css env).
Proof.
  intros ops env0 env p members css sorts hr;rewrite BlockInstallGeometry.constructors_install;apply batch_reserved.
  intros ci hi;unfold BlockInstallGeometry.ctorInfos in hi;apply in_map_iff in hi as[[cv nf][<- hi]].
  exact(constructor_unreserved _ _ _ _ _ _ _ hr cv nf hi).
Qed.
Lemma constructor_back:forall css np env,OrdinaryBack env(B.consBlockCtors np css env).
Proof.
  intros;rewrite BlockInstallGeometry.constructors_install;apply batch_back.
  intros ci hi;unfold BlockInstallGeometry.ctorInfos in hi;apply in_map_iff in hi as[[cv nf][<- hi]];reflexivity.
Qed.
Lemma recursor_data:forall entries find p i ci,In ci(BlockRecursorGeometry.infos find p i entries)->
  SourceOrdinaryShape.dataInfo ci=true.
Proof.
  induction entries as[|[cv[m rhss]]rest ih];intros find p i ci hi;[contradiction|].
  cbn[BlockRecursorGeometry.infos]in hi;destruct hi as[<-|hi];[reflexivity|exact(ih _ _ _ _ hi)].
Qed.
Lemma recursor_back:forall entries find p i env,OrdinaryBack env(consBlockRecsT find p i entries env).
Proof. intros;rewrite BlockRecursorGeometry.installed;apply batch_back;intros;eapply recursor_data;eassumption. Qed.
Lemma recursor_reserved:forall ops env p nested params table rd initial cvs block out,
  genRecCheck ops env p nested params table rd initial cvs block=ret out->
  Reserved env(consBlockRecsT(Env_find env)p 0 out env).
Proof.
  intros ops env p nested params table rd initial cvs block out hr.
  destruct(SourceRecursorWitness.extract _ _ _ _ _ _ _ _ _ _ _ hr)as[g[pre[gens hf]]].
  destruct hf as[hp horiginal hk helim hparams hnp hslots hlevel hn hctors hminor hformers hprefix hpvalue ht hrr].
  destruct(BlockRecursorFacts.classRecTysOk_checked _ _ _ _ _ _ _ _ ht)as[hlen[hinc[hcls hgen]]].
  pose proof(proj2(BlockRecursorFacts.classRecsRulesOk_generated _ _ _ _ _ _ _ _ hrr))as he.
  rewrite firstn_all2 in he by lia.
  rewrite BlockRecursorGeometry.installed;apply batch_reserved;intros ci hi.
  pose proof(BlockRecursorGeometry.member _ _ _ _ _ hi)as hc;rewrite he in hc.
  exact(proj1(proj2(proj1(Forall_forall _ _)hgen(toConstantVal ci)hc))).
Qed.
Theorem block:forall ops env decl raw out,checkBlock ops env decl raw=ret out->
  Reserved env out /\ OrdinaryBack env out.
Proof.
  intros ops env decl raw out hr;destruct(checkBlock_run _ _ _ _ _ hr)as[hcn[hmn[q[hp ht]]]].
  unfold checkBlockPass in hp.
  apply bind_ok in hp as[[env1[cvs p]][hi hp]];apply bind_ok in hp as[[css sorts][hc hp]].
  apply bind_ok in hp as[[ctx holes][hctx hp]];apply bind_ok in hp as[[rd ms][hclasses hp]].
  apply bind_ok in hp as[[kinds[nfs st]][hpos hp]];apply bind_ok in hp as[final[hs hp]].
  inversion hp;subst q;clear hp.
  destruct(checkBlockTail_run _ _ _ _ ht)as[indexSorts[recs[hidx[hrec htable]]]].
  cbn[passShape passEnv passFormers passCtors passKinds passParams passTable passReading passClasses passSorts]in hidx,hrec,htable.
  pose proof(SourceTableModel.lookup _ _ (checkBlockTables_constants _ _ _ _ htable))as tables.
  split.
  - intros n hn;rewrite tables,(recursor_reserved _ _ _ _ _ _ _ _ _ _ _ hrec n hn),
      (constructor_reserved _ _ _ _ _ _ _ hc n hn).
    exact(TemporaryBasisFacts.reserved_back _ _ _ _ _ _ _ hi n hn).
  - intros n ci hd hf;rewrite tables in hf.
    apply(recursor_back _ _ _ _ _ n ci hd)in hf.
    apply(constructor_back _ _ _ n ci hd)in hf.
    exact(former_back _ _ _ _ _ _ _ hi n ci hd hf).
Qed.
End SourceBlockConservative.
Print Assumptions SourceBlockConservative.block.
