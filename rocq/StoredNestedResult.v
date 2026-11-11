(** Stored result indices agree with the actual normalized nested
    constructor result at every candidate tuple. The exact residual
    syntax and simultaneous replacement establish the equation; frozen
    name support transports it into the installed datum's readings. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity OpenTyping HoleMono SourceFrame SourceResolveSyntax SourceModelExtension ResolvedReading
  NestedPosDeriv NestedSubstitutionReading NestedGroupSubstitution NestedFrameFields NestedTelescopeSubstitution
  NestedFrozenFields NestedParameterReading NestedFrameResult ReplacementSpines StoredLfpDatum StoredFormerSyntax
  StoredConstructorReading StoredContainerCoverage StoredContainerGroup StoredGroupValues StoredGroupValuation.
Import ListNotations.
Unset Implicit Arguments.
Module StoredNestedResult.
Import BlockInstallation BlockPositivity OpenTyping.
Section Result.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(datum:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:StoredConstructorReading.Holds C M H datum env.
Hypothesis metadata:StoredContainerCoverage.BlockOk env ctx datum.
Theorem constructor:forall hi us ds grp c j cv np nf crest prog kinds fields res ts,
  StoredContainerGroup.Facts ctx datum hi us ds grp->c<StoredLfpDatum.members datum->
  Forall(SourceFrame.Frame hi)ds->StoredConstructorReading.Entry C M H datum env c j cv np nf->
  NoDup(cv_lparams cv)->length us=length(cv_lparams cv)->length ds=np->
  nestCrest(map fst grp)us ds(NestedPositivity.grpHoles hi grp)
    (instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest->
  NestedPositivity.PosD ops env ctx(NestedPositivity.tele prog(hi+length grp)nf 0 crest kinds fields res)ts->
  SourceFrame.Frame(hi+length grp)crest->forall rho base X xs,length xs=nf->
  let psi:=UniverseCompare.substFn phi(cv_lparams cv)us in
  let ps:=NestedSubstitutionReading.readValues cval env phi hi rho ds in
  let params:=HoleMonotonicity.consList ps base in
  let target:=HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp params X)rho in
  map(fun e=>interp cval env phi(HoleMonotonicity.consList xs target)(readAt(hi+length grp+nf)e))(getAppArgs res)=
  map(interp(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (HoleMonotonicity.consList xs(StoredLfpDatum.frame C M H datum psi params X)))(StoredLfpDatum.resultIndices datum psi c j).
Proof.
  intros hi us ds grp c j cv np nf crest prog kinds fields res ts group selected frames stored unique levels count run deriv framed
    rho base X xs size psi ps params target.
  pose proof(StoredConstructorReading.names C M H datum env readings)as names.
  destruct(StoredConstructorReading.canonical C M H datum env c j cv np nf stored)as[a[canon[free data]]].
  destruct(data psi)as[param_count[field_count[rawfields[types[reading[rawcount[holes domains]]]]]]].
  assert(rawbound:bvarBound(cv_type cv)=0)by(pose proof(proj1(SourceFrame.bounded_spec _ 0)(StoredConstructorReading.bounded C M H datum env c j cv np nf stored));lia).
  assert(reading':readAt(length ds+length(StoredLfpDatum.names datum))a=
    InductiveBlocks.mkPis rawfields(mkAppN(EBVar(nf+(length(StoredLfpDatum.names datum)-1-c)))(StoredLfpDatum.resultIndices datum psi c j))).
  { rewrite count,names;exact reading. }
  pose proof(NestedFrameResult.result cval env phi(em_cval_congr model)ops ctx prog hi(StoredLfpDatum.names datum)grp
    (cv_lparams cv)us ds(cv_type cv)a rawfields c nf(StoredLfpDatum.resultIndices datum psi c j)crest kinds fields res ts
    unique levels(StoredContainerGroup.complete _ _ _ _ _ _ group)ltac:(rewrite names;exact selected)frames
    (StoredConstructorReading.closed C M H datum env c j cv np nf stored)rawbound ltac:(rewrite count;exact canon)
    free reading' rawcount run deriv framed target base xs size)as equal.
  etransitivity;[exact equal|].
  assert(frame:NestedFrameFields.sourceFrame cval env phi ds
    (NestedGroupSubstitution.reorder(StoredLfpDatum.names datum)(map fst grp)(NestedPositivity.grpHoles hi grp))
      (hi+length grp)target base=StoredLfpDatum.frame C M H datum psi params X).
  { apply StoredGroupValuation.frame;[exact(StoredContainerCoverage.names_unique env ctx datum metadata)|exact names|
      intro n;apply(StoredContainerGroup.complete _ _ _ _ _ _ group)|exact frames]. }
  rewrite frame.
  assert(support:Forall(SourceResolveSyntax.R(StoredLfpDatum.frozenEnv datum))(StoredLfpDatum.resultIndices datum psi c j)).
  { pose proof(NestedFrozenFields.close_support a(StoredLfpDatum.frozenEnv datum)
      (StoredConstructorReading.canonical_resolved C M H datum env c j cv np nf stored a canon)(np+StoredLfpDatum.members datum)0)as all.
    fold(readAt(np+StoredLfpDatum.members datum)a)in all;rewrite reading in all.
    pose proof(proj2(NestedParameterReading.strip_support _ _ _ _ (NestedTelescopeSubstitution.strip_mkPis rawfields _)
      (StoredLfpDatum.frozenEnv datum)all))as tail.
    pose proof(SourceResolveSyntax.args _ (StoredLfpDatum.frozenEnv datum)tail)as indices.
    rewrite ReplacementSpines.getAppArgs_apps in indices;exact indices. }
  apply map_ext_in;intros e member.
  exact(ResolvedReading.interp_resolved(StoredLfpDatum.frozenValues datum)cval(StoredLfpDatum.frozenEnv datum)env
    (SourceModelExtension.lookup _ _ _ _(StoredFormerSyntax.frozen env cval datum syntax))
    (SourceModelExtension.values _ _ _ _(StoredFormerSyntax.frozen env cval datum syntax))e
    (proj1(Forall_forall _ _)support e member)psi _).
Qed.
End Result.
End StoredNestedResult.
Print Assumptions StoredNestedResult.constructor.
