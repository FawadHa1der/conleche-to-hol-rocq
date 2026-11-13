(** Executed old-model parameter inference suffices to type actual group
    applications at a current-model ancestor valuation. Only those typed
    annotations and named applications are transported through growth. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare BlockInstall BlockPositivity
  OpenTyping SourceFrame SourceVariableBindings HoleMono GeneratedPrefixClosed NestedPosDeriv NestedIndexSyntax
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredFormerLevels StoredContainerGroup
  NestedSubstitutionReading SourceActualNestedHole SourceStackBindings SourceNodeReadback SourceNodeValuation SourceStackSatisfaction
  SourceModelExtension SourceTypedModelExtension SourceNamedApplicationExtension.
Import ListNotations.
Unset Implicit Arguments.
Module SourceReflectedGroupContext.
Import BlockInstallation BlockPositivity NestedPositivity OpenTyping.
Section Group.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(next:Env)(nextval:Name->(Name->nat)->V)
  (phi:Name->nat)(ctx:NestCtx)(datum:StoredLfpDatum.Data V)(base:nat->V)(xs:list V).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H nextval next phi ctx base xs).
Hypothesis growth:SourceModelExtension.Holds env cval next nextval.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis levels:StoredFormerLevels.Holds env cval datum.
Theorem typed:forall occ us ds grp lps paramBase,
  StoredContainerGroup.Facts ctx datum(hiAt ctx(length occ))us ds grp->
  (forall m cv caps,m<StoredLfpDatum.members datum->Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->cv_lparams cv=lps)->
  Forall(SourceFrame.Frame(hiAt ctx(length occ)))ds->
  (forall a,In a ds->WellDenoted cval env phi(trueVal occ)(readAt(hiAt ctx(length occ))a))->
  let psi:=UniverseCompare.substFn phi lps us in
  let params:=HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi(hiAt ctx(length occ))(trueVal occ)ds)paramBase in
  length ds=length(StoredLfpDatum.params datum psi)->StoredLfpDatum.ParameterSat C M H datum psi params->
  Forall(SourceStackSatisfaction.TypedHole C M H nextval next phi ctx base xs occ)(rev(grpNews us ds(hiAt ctx(length occ))grp)).
Proof.
  intros occ us ds grp lps paramBase group common frames arguments psi params count fit.
  apply Forall_forall;intros h inside;apply in_rev in inside.
  unfold grpNews in inside;apply in_map_iff in inside as[p[<- inside]].
  destruct(StoredContainerGroup.members _ _ _ _ _ _ group p inside)as[m[bound name]].
  destruct(StoredContainerGroup.instantiated _ _ _ _ _ _ group p inside)as[ni run].
  destruct(NestedIndexSyntax.checked ctx(hiAt ctx(length occ))_ ni(snd p)run)
    as[cv[caps[s[found[arity[strip[instantiate rest]]]]]]].
  cbn[keyName keyArgs keyLevels]in found,arity,instantiate.
  rewrite lookup,name in found.
  pose proof(common m cv caps bound found)as declared.
  destruct(SourceActualNestedHole.specialized C M H env model datum clause signature syntax levels
    m cv caps us ds(snd p)(hiAt ctx(length occ))phi(trueVal occ)paramBase bound found arity instantiate frames arguments
    ltac:(rewrite declared;exact count)ltac:(rewrite declared;exact fit))as[framed[typed member]].
  destruct(SourceTypedModelExtension.type_at env next cval nextval growth phi(trueVal occ)(hiAt ctx(length occ))(snd p)typed)
    as[current equal].
  unfold SourceStackSatisfaction.TypedHole;cbn[holeKey keyArgs keyName keyLevels].
  rewrite(SourceStackBindings.group_type ctx(hiAt ctx(length occ))us ds grp
    (StoredContainerGroup.instantiated _ _ _ _ _ _ group)p inside).
  rewrite name;split;[exact frames|split;[exact framed|split;[exact current|]]].
  pose proof(SourceNamedApplicationExtension.reading env next cval nextval growth _ _ us ds _ phi(trueVal occ)found arguments)as app_equal.
  rewrite equal.
  exact(eq_ind _ (fun v=>P.mem C v(interp cval env phi(trueVal occ)(readAt(hiAt ctx(length occ))(snd p)))) member _ (eq_sym app_equal)).
Qed.
End Group.
End SourceReflectedGroupContext.
Print Assumptions SourceReflectedGroupContext.typed.
