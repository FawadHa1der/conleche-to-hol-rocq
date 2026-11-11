(** Checked group instantiations and fitted raw parameter signatures
    establish the whole actual nested-hole context at its read-back
    valuation. No candidate-hole interpretation is supplied. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare BlockInstall BlockPositivity
  OpenTyping SourceFrame SourceVariableBindings HoleMono GeneratedPrefixClosed NestedPosDeriv NestedIndexSyntax
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredFormerLevels StoredContainerGroup
  NestedSubstitutionReading SourceActualNestedHole SourceStackBindings SourceNodeReadback SourceNodeValuation SourceStackSatisfaction.
Import ListNotations.
Unset Implicit Arguments.
Module SourceActualGroupContext.
Import BlockInstallation BlockPositivity NestedPositivity OpenTyping.
Section Group.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ctx:NestCtx)(datum:StoredLfpDatum.Data V)(base:nat->V)(xs:list V).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs).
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
  Forall(SourceStackSatisfaction.TypedHole C M H cval env phi ctx base xs occ)(rev(grpNews us ds(hiAt ctx(length occ))grp)).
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
  unfold SourceStackSatisfaction.TypedHole;cbn[holeKey keyArgs keyName keyLevels].
  rewrite(SourceStackBindings.group_type ctx(hiAt ctx(length occ))us ds grp
    (StoredContainerGroup.instantiated _ _ _ _ _ _ group)p inside).
  rewrite name;exact(conj frames(conj framed(conj typed member))).
Qed.
End Group.
End SourceActualGroupContext.
Print Assumptions SourceActualGroupContext.typed.
