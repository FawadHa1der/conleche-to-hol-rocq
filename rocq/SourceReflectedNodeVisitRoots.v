(** A fixed outside-node constructor selects its executed visit before
    candidate valuations and tuples are quantified. Every fitted candidate
    uses that exact visit, preserving forest identity for call landing. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockInstall BlockPositivity CoreReduction CoreKnot OpenTyping HoleMono SourceFrame SourceClaims
  SourceVariableBindings SourceOpenBindings NestedSubstitutionReading SourceModelExtension
  SourceIndependentContextReflection StoredLfpDatum StoredFormerSignature StoredFormerSyntax
  StoredConstructorReading StoredContainerCoverage SourcePosTree SourceNodeRuns SourceNodeList SourceNodeParameters SourceReflectedConstructorVisit SourceFramedReading FlatTeleAcc Tuple NestedPosDeriv NestedPosRecords
  NestedVisitOrder NestedVisitRoots NestedTelescopeLengths SourceNodeMetadata SourceCanonicalNodeGroup StoredGroupConstructors StoredContainerGroup
  SourceNodeReadyMotive StoredGroupValues SourceStackBindings.
Import ListNotations.
Unset Implicit Arguments.
Module SourceReflectedNodeVisitRoots.
Import BlockInstallation BlockPositivity CoreReduction CoreKnot OpenTyping NestedPositivity.
Section Extension.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(next:Env)(nextval:Name->(Name->nat)->V)
  (phi:Name->nat)(mode:CheckMode)(ctx:NestCtx)(own:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis growth:SourceModelExtension.Holds env cval next nextval.
Variable presentations:StoredContainerCoverage.Presentations C M H cval.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis signatures:forall datum,In datum blocks->StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Hypothesis infer_calls:forall f d e ty,infer(pureKnot mode f)env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis defeq_calls:forall f d a b,defeq(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall f d a b,defeqE(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis sort:forall f d ty u,opEnsureSort(opsAt mode f)env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Hypothesis normal:forall f d e nf,opWhnf(opsAt mode f)env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem checked:forall fuel t vars table,
  let datum:=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t))in
  let psi:=UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))in
  let prog:=SourcePosTree.ancestor t in let us:=keyLevels(SourcePosTree.key t)in
  let ds:=keyArgs(SourcePosTree.key t)in let grp:=SourcePosTree.group t in
  SourceNodeRuns.Runs(opsAt mode fuel)env ctx t->length vars=hiAt ctx(length prog)->
  SourceOpenBindings.Bound vars->Forall(SourceFrame.Frame(length vars))ds->Forall(SourceVariableBindings.Known vars)ds->
  SourceIndependentContextReflection.Reflect env next cval nextval phi vars->
  NestedPosRecords.FrameRec(opsAt mode fuel)env ctx table prog us ds grp->
  forall c,c<StoredLfpDatum.members datum->forall j,j<StoredLfpDatum.constructorCount datum c->
  exists cv nf crest kinds fields res visits,
    StoredConstructorReading.Entry C M H datum env c j cv(length ds)nf /\
    nestCrest(map fst grp)us ds(grpHoles(length vars)grp)(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest /\
    PosD(opsAt mode fuel)env ctx(tele(rev(grpNews us ds(length vars)grp)++prog)
      (length vars+length grp)nf 0 crest kinds fields res)visits /\
    NestedVisitRoots.Included visits(SourcePosTree.children t) /\
    NestedVisitOrder.Included visits(SourcePosTree.children t) /\
    In(nestCtorNf ctx(rev(grpNews us ds(length vars)grp)++prog)(length vars+length grp)us ds cv fields res)table /\
    length fields=nf /\length kinds=nf /\
  forall sigma base Y,Sat nextval next phi(SourceVariableBindings.ContextOf vars)sigma->
  let params:=HoleMonotonicity.consList(NestedSubstitutionReading.readValues nextval next phi(length vars)sigma ds)base in
  let target:=HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp params Y)sigma in
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi params)Y->
  forall idx xs,StoredLfpDatum.Fits C M H datum psi params Y idx c j xs->
    SourceFramedReading.At env model phi target(length vars+length grp)crest /\
    HoleMonotonicity.SpineFit nextval next phi target(FlatTelescopeAccessibility.readFields(length vars+length grp)fields)xs /\
    Sat nextval next phi(SourceVariableBindings.ContextOf(vars++grpHoles(length vars)grp))target.
Proof.
  intros fuel t vars table datum psi prog us ds grp run depth bound frames known reflected recorded c member j ctor_bound.
  destruct(SourceCanonicalNodeGroup.selected C M H env ctx cval own presentations cover _ t run)as[selected[stored group]].
  fold datum in selected,stored,group;fold prog us ds grp in group;rewrite <-depth in group.
  pose proof(StoredContainerCoverage.block_metadata env ctx blocks cover datum stored)as metadata.
  destruct(SourceNodeMetadata.parts _ _ _ _ _ _ _ _(proj1 run))as[cs[container[collected[[frame_out inferred]walked]]]].
  fold prog us ds grp in collected,inferred,walked;rewrite <-depth in inferred,walked.
  destruct(StoredGroupConstructors.selected C M H env ctx datum(readings datum stored)metadata _ _ _ _ _ group collected c member j ctor_bound)
    as[cv[nf[inside entry]]].
  destruct(NestedVisitRoots.constructor(opsAt mode fuel)env ctx _ _ walked cv nf inside)
    as[crest[kinds[fields[res[visits[crest_run[visit root_included]]]]]]].
  pose proof(NestedVisitRoots.forest _ _ root_included)as included.
  destruct(SourceNodeMetadata.checked C M H env ctx cval own presentations cover syntax readings _ t run)
    as[lps[unique[arity[counts[common[key_levels[group_levels head_run]]]]]]].
  fold datum in common.
  destruct(common c member)as[former[caps[found same]]].
  destruct(StoredConstructorReading.common_levels C M H datum env c j cv(length ds)nf entry c member)as[other[info[found' same']]].
  rewrite found in found';inversion found';subst other info.
  assert(ctor_levels:cv_lparams cv=lps)by(congruence).
  assert(value_levels:psi=UniverseCompare.substFn phi(cv_lparams cv)us).
  { unfold psi;rewrite key_levels,ctor_levels;reflexivity. }
  assert(level_count:length us=length(cv_lparams cv))by(rewrite ctor_levels;exact arity).
  assert(inTable:In(nestCtorNf ctx(rev(grpNews us ds(length vars)grp)++prog)(length vars+length grp)us ds cv fields res)table).
  { unfold NestedPosRecords.FrameRec in recorded;rewrite <-depth in recorded.
    exact(recorded cs collected(cv,nf)inside crest kinds fields res visits crest_run visit). }
  destruct(NestedTelescopeLengths.lengths _ _ _ _ _ visit)as[kind_count field_count].
  exists cv,nf,crest,kinds,fields,res,visits;split;[exact entry|split;[exact crest_run|split;[exact visit|split;[exact root_included|split;[exact included|split;[exact inTable|split;[exact field_count|split;[exact kind_count|]]]]]]]].
  intros sigma base Y sat params target typed idx xs fit.
  unfold target,params in *;rewrite value_levels in *.
  exact(SourceReflectedConstructorVisit.checked C M H env model next nextval phi mode fuel ctx datum growth
    (StoredContainerCoverage.clauses C M H cval presentations datum stored)(signatures datum stored)(syntax datum stored)(readings datum stored)
    metadata(StoredContainerCoverage.find_matches env ctx blocks cover)infer_calls defeq_calls eager_calls(sort fuel)(normal fuel)
    vars us ds grp cs(rev(grpNews us ds(length vars)grp)++prog)(SourcePosTree.children t)c j cv(length ds)nf crest kinds fields res visits frame_out
    group bound frames known reflected inferred entry level_count eq_refl walked inside crest_run visit sigma base Y sat typed idx xs fit).
Qed.
End Extension.
End SourceReflectedNodeVisitRoots.
Print Assumptions SourceReflectedNodeVisitRoots.checked.
