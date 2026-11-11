(** Exact ordered container metadata for the actual constructed block,
    including empty members and their common universe parameters. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot SourceClaims
  FormerCheckFacts AcceptedMotiveRange AcceptedIndexBounds AcceptedParameterIndexBounds AcceptedHoleContext
  GeneralBlockConstruction GeneralBlockReadings GeneralStoredParameters GeneralStoredDatum
  SourceFlatPassWitness SourceInstalledInvariant SourceInstalledResolution SourceServices
  SourceRawTelescope StoredFieldsTyping StoredLfpDatum TupleTower HoleMono HoleFrame FlatTeleAcc
  SourceFramedReading SourceConstructorAnnotations SourceConstructorSizing ConstructorStageConditions
  RecordedConstructorChecks AbsoluteFieldChecks SourceFlatBlockAccessibility FlatBlockAccess
  GeneralStoredFieldReading StoredIndexedFrame SourceNormalFieldTyping IndexedCtor StoredIndexedDatum
  GeneralStoredFields SourceCandidateIndexFit AcceptedCtorReturn ConstructorGroupFacts ConstructorBatchFacts
  GeneralStoredScopes BoundedTelescopeFrames BoundedBlockFrames StoredIndexedCarrier CurriedFormerInstall CurriedConstructorInstall
  GeneralStoredValueFrames GeneralStoredConstructorParams SourceModelExtension SpineModel FlatBlockValues CtorReturn CtorDataExtraction CheckedContainerRows GeneralBlockContainerNames
  StoredContainerCoverage BlockHoleFacts AcceptedBlockMetadata.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralStoredMetadata.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Module D:=StoredLfpDatum.
Section Indices.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:GeneralBlockConstruction.Result C M H env old ops rawp q out.
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops rawp q out result).
Local Abbreviation holes:=(GeneralBlockConstruction.holes C M H env old ops rawp q out result).
Local Abbreviation first:=(GeneralBlockConstruction.first C M H env old ops rawp q out result).
Local Abbreviation rows:=(GeneralBlockConstruction.index_rows C M H env old ops rawp q out result).
Local Abbreviation cval:=(em_cval first).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation datum:=(GeneralStoredDatum.datum C M H env old mode fuel rawp q out result).
Local Definition facts:=GeneralBlockConstruction.source C M H env old ops rawp q out result.
Local Definition block_run:=SourceFlatPassWitness.formers _ _ _ _ _ _ _ _ facts.
Local Definition context_run:=SourceFlatPassWitness.context _ _ _ _ _ _ _ _ facts.
Local Abbreviation outs:=(GeneralBlockConstruction.outputs C M H env old ops rawp q out result).
Local Abbreviation dss:=(GeneralBlockConstruction.data C M H env old ops rawp q out result).
Local Abbreviation data:=(fun m=>nth m dss []).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation sortss:=(fun m=>nth m(passSorts q)[]).
Local Abbreviation w psi:=(Level_eval psi(ctxSort ctx)).
Local Abbreviation u psi:=(fun m=>Level_eval psi(AcceptedIndexBounds.level ctx rows m)).
Local Definition alignment:=SourceFlatPassWitness.alignment _ _ _ _ _ _ _ _ facts.
Local Definition abs_run:=SourceFlatPassWitness.absolute _ _ _ _ _ _ _ _ facts.
Local Definition infer:=GeneralBlockConstruction.infer_first C M H env old ops rawp q out result.
Local Definition sort:=GeneralBlockConstruction.sort_first C M H env old ops rawp q out result.
Local Definition normal:=GeneralBlockConstruction.normal_first C M H env old ops rawp q out result.
Local Definition growth:=GeneralBlockConstruction.first_growth C M H env old ops rawp q out result.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Hypothesis installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock ops env decl rawp=ret out.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Local Definition calls psi:=SourceInstalledInvariant.core C M H env old installed psi fuel mode verified.
Local Definition types psi cv hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls cv hc psi rho.
Lemma unique:NoDup(ctxNames ctx).
Proof. eapply GeneralBlockReadings.names_unique with(decl:=decl);eassumption. Qed.
Lemma index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Proof. intros m cv member;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV member);reflexivity. Qed.
Local Abbreviation final:=(GeneralBlockConstruction.final C M H env old ops rawp q out result).
Local Definition first_extension:=GeneralBlockReadings.first_extension C M H env old mode fuel rawp q out result.
Lemma names:map cv_name cvs=ctxNames ctx.
Proof. exact(GeneralBlockReadings.names C M H env old mode fuel rawp q out result). Qed.
Lemma member_at:forall m,m<D.members datum->nth_error cvs m=Some(nth m cvs InductiveBlocks.defaultCV).
Proof. intros m hm;apply nth_error_nth';change(m<length(ctxNames ctx))in hm;rewrite <-names,length_map in hm;exact hm. Qed.
Lemma member_name:forall m,m<D.members datum->D.member datum m=cv_name(nth m cvs InductiveBlocks.defaultCV).
Proof.
  intros m hm;change(nth m(ctxNames ctx)NAnon=cv_name(nth m cvs InductiveBlocks.defaultCV)).
  assert(hn:nth_error(ctxNames ctx)m=Some(cv_name(nth m cvs InductiveBlocks.defaultCV))).
  { rewrite <-names,nth_error_map,(member_at m hm);reflexivity. }
  exact(nth_error_nth _ _ NAnon hn).
Qed.
Lemma member_lookup:forall m,m<D.members datum->
  Env_find out(D.member datum m)=Some(CIInd(nth m cvs InductiveBlocks.defaultCV)(InductiveBlocks.blockCapsAt p m isRec)).
Proof.
  intros m hm;rewrite member_name by exact hm;apply(SourceModelExtension.lookup _ _ _ _ first_extension).
  exact(AcceptedBlockMetadata.former_lookup ops env env1 rawp p isRec cvs ctx holes block_run context_run unique m _ (member_at m hm)).
Qed.
Lemma row:forall m,m<D.members datum->nth_error ctors m=Some(InductiveBlocks.ms_ctors(nth m(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember)).
Proof. intros m hm;apply(GeneralBlockContainerNames.row C M H env old ops rawp q out result);apply nth_error_Some;rewrite(member_at m hm);discriminate. Qed.
Lemma row_count:forall m cs,nth_error ctors m=Some cs->length cs=D.constructorCount datum m.
Proof.
  intros m cs hc;pose proof(ConstructorBatchFacts.group_matches _ _ _ _ _ _ _ alignment m cs hc)as aligned.
  destruct(ConstructorDataExtraction.triple_lengths _ _ _ _ _ _ _ aligned)as[h1 h2].
  unfold ConstructorBatchFacts.outputs,ConstructorBatchFacts.data in h1,h2.
  change(length cs=length(FlatBlockAccessibility.fields ctx data m));unfold FlatBlockAccessibility.fields;rewrite length_map;lia.
Qed.
Lemma constructor_name:forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->D.constructorName datum m j=cv_name cv.
Proof.
  intros m cs hc j cv nf hj;change(cv_name(fst(nth j(nth m ctors[])(InductiveBlocks.defaultCV,0)))=cv_name cv).
  rewrite(nth_error_nth _ _ []hc),(nth_error_nth _ _ (InductiveBlocks.defaultCV,0)hj);reflexivity.
Qed.
Lemma constructor_lookup:forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  Env_find out(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf).
Proof.
  intros m cs hc j cv nf hj;destruct(GeneralBlockConstruction.constructor_values C M H env old ops rawp q out result m cs hc j cv nf hj)as[found assigned].
  exact(SourceModelExtension.lookup _ _ _ _(GeneralBlockConstruction.final_growth C M H env old ops rawp q out result)_ _ found).
Qed.
Lemma caps_all:forall m,caps_all(InductiveBlocks.blockCapsAt p m isRec)=ctxNames ctx.
Proof.
  intro m;rewrite(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run));unfold InductiveBlocks.blockCapsAt;
    destruct(InductiveBlocks.ms_ctors(nth m(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember))as[|[cv nf][|ca cs]];reflexivity.
Qed.
Lemma caps_params:forall m,caps_nparams(InductiveBlocks.blockCapsAt p m isRec)=ctxNumParams ctx.
Proof.
  intro m;rewrite(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))));unfold InductiveBlocks.blockCapsAt;
    destruct(InductiveBlocks.ms_ctors(nth m(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember))as[|[cv nf][|ca cs]];reflexivity.
Qed.
Lemma container:forall target,(forall n,ctxFind target n=Env_find out n)->forall m,m<D.members datum->
  nestContainer target(D.member datum m)=Some(ctxNumParams ctx,InductiveBlocks.ms_ctors(nth m(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember)).
Proof.
  intros target find m hm;eapply CheckedContainerRows.container.
  - rewrite find;exact(member_lookup m hm).
  - exact(GeneralBlockContainerNames.advertised p m isRec).
  - exact(caps_params m).
  - intros cv nf hin;apply In_nth_error in hin as[j hj];split.
    + rewrite find;exact(constructor_lookup m _ (row m hm)j cv nf hj).
    + destruct(GeneralStoredConstructorParams.selected C M H env old mode fuel rawp q out result m _ (row m hm)j cv nf hj)as[sorts run].
      change(nestCtorEntry(nth m(ctxNames ctx)NAnon)(CICtor cv(ctxNumParams ctx)nf)=Some(cv,(ctxNumParams ctx,nf))).
      eapply CheckedContainerRows.entry;exact run.
Qed.
Lemma member_levels:forall m,m<D.members datum->cv_lparams(nth m cvs InductiveBlocks.defaultCV)=ctxLps ctx.
Proof.
  intros m hm;exact(AcceptedBlockMetadata.former_levels ops env env1 sourceNp decl rawp p isRec cvs ctx holes
    shape block_run context_run m _ (member_at m hm)).
Qed.
Lemma member_unique_levels:forall m,m<D.members datum->NoDup(cv_lparams(nth m cvs InductiveBlocks.defaultCV)).
Proof.
  intros m hm;destruct(proj2(proj2(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ block_run)))m _ (member_at m hm))as[ms[hms[run rest]]].
  pose proof(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ run))))as checked.
  apply FormerCheckFacts.name_nodup_true;exact(proj1(proj2(proj2(checkConstantVal_inv _ _ _ checked)))).
Qed.
Theorem metadata:forall target,(forall n,ctxFind target n=Env_find out n)->StoredContainerCoverage.BlockOk out target datum.
Proof.
  intros target find;constructor.
  - exact unique.
  - intros m hm cv caps lookup;pose proof(member_lookup m hm)as found;rewrite lookup in found;inversion found;subst cv caps;exact(caps_all m).
  - intros m hm;exists(ctxNumParams ctx),(InductiveBlocks.ms_ctors(nth m(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember));split.
    + exact(container target find m hm).
    + split;[exact(row_count m _ (row m hm))|].
      intros j cv nf hj;rewrite(constructor_name m _ (row m hm)j cv nf hj);exact(constructor_lookup m _ (row m hm)j cv nf hj).
  - intros m hm np empty;rewrite(container target find m hm)in empty;inversion empty;subst np.
    exists(nth m cvs InductiveBlocks.defaultCV),(InductiveBlocks.blockCapsAt p m isRec);split;[exact(member_lookup m hm)|].
    split;[exact(member_unique_levels m hm)|];split.
    + intro psi;exact(GeneralStoredParameters.length_common C M H env old mode fuel rawp q out result).
    + intros j hj;exists(nth j cvs InductiveBlocks.defaultCV),(InductiveBlocks.blockCapsAt p j isRec);split;[exact(member_lookup j hj)|].
      rewrite(member_levels m hm),(member_levels j hj);reflexivity.
Qed.
End Indices.
End GeneralStoredMetadata.
Print Assumptions GeneralStoredMetadata.metadata.
