(** Every actual node retains N2 for every member of its selected group.
    At valuations agreeing outside member/frame holes, its index sets
    equal the concrete node frame's, including cached root visits. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockInstall BlockPositivity OpenTyping HoleMono SourceFrame SourceVariableBindings SourceOpenBindings
  StoredLfpDatum StoredFormerSyntax StoredConstructorReading StoredContainerCoverage StoredContainerGroup
  TelescopeAgreement StoredPreservingIndexN2 StoredIndexBase NestedSubstitutionReading SourcePosTree SourceNodeRuns SourceNodeList
  SourceNodeMetadata SourceCanonicalNodeGroup SourceNodeValuation SourceNodeAncestorFrame.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeIndexAgreement.
Import BlockInstallation BlockPositivity OpenTyping.
Section Agreement.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Variables(env:Env)(ctx:NestCtx)(cval:Name->(Name->nat)->V)(own:StoredLfpDatum.Data V)
  (presentations:StoredContainerCoverage.Presentations C M H cval).
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Theorem member:forall ops t phi base xs rho,
  let datum:=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t))in
  let psi:=UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))in
  let dep:=hiAt ctx(length(SourcePosTree.ancestor t))in
  SourceNodeRuns.Runs ops env ctx t->ctxNumParams ctx<=length xs->
  Forall(SourceFrame.Frame dep)(keyArgs(SourcePosTree.key t))->
  HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles dep(ctxNumParams ctx)dep)rho
    (SourceNodeValuation.trueVal C M H cval env phi ctx base xs(SourcePosTree.ancestor t))->
  forall m,m<StoredLfpDatum.members datum->
  StoredLfpDatum.indices C M H datum psi
    (HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi dep rho(keyArgs(SourcePosTree.key t)))base)m=
    StoredLfpDatum.indices C M H datum psi(SourceNodeList.nodeFrame C M H cval env ctx phi base xs t)m.
Proof.
  intros ops t phi base xs rho datum psi dep run prefix frames agree m bound.
  destruct(SourceCanonicalNodeGroup.selected C M H env ctx cval own presentations cover ops t run)as[selected[recorded group]].
  fold datum in recorded,group.
  pose proof(StoredContainerCoverage.clauses C M H cval presentations datum recorded)as clause.
  destruct(SourceNodeMetadata.checked C M H env ctx cval own presentations cover syntax readings ops t run)
    as[lps[unique[arity[counts[common[key_levels[group_levels rest]]]]]]].
  fold datum in counts,common.
  destruct(common m bound)as[cv[caps[found raw_levels]]].
  destruct(StoredContainerGroup.all_members V ctx datum _ _ _ _
    (StoredContainerCoverage.names_length C M H cval presentations datum recorded)group m bound)as[_ inside].
  apply in_map_iff in inside as[p[name belongs]].
  destruct(StoredContainerGroup.instantiated _ _ _ _ _ _ group p belongs)as[ni checked].
  rewrite name in checked.
  assert(levels:cv_lparams cv=SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))by(rewrite raw_levels,key_levels;reflexivity).
  assert(count:length(keyArgs(SourcePosTree.key t))=length(StoredLfpDatum.ownParams datum m psi)).
  { rewrite(StoredLfpDatum.parameter_length C M H datum cval clause m bound psi),counts;reflexivity. }
  pose proof(StoredPreservingIndexN2.member C M H env cval datum(syntax datum recorded)ctx dep m cv caps
    (keyLevels(SourcePosTree.key t))(keyArgs(SourcePosTree.key t))ni(snd p)dep bound found
    (StoredContainerCoverage.find_matches env ctx blocks cover)checked frames phi
    ltac:(rewrite levels;exact count)rho _ agree)as domains.
  rewrite levels in domains;fold psi in domains.
  pose proof(TelescopeAgreement.index_set C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)
    psi _ _ _ domains(StoredLfpDatum.indexLevel datum m psi))as equal.
  rewrite(SourceNodeAncestorFrame.reading C M H TupleExt cval env ctx phi base xs t prefix(proj1(proj2(proj2 run)))frames).
  unfold NestedSubstitutionReading.readValues.
  etransitivity.
  - exact(StoredIndexBase.indices C M H env cval datum clause(syntax datum recorded)m psi (map(fun a=>interp cval env phi rho(readAt dep a))(keyArgs(SourcePosTree.key t)))base rho bound
      ltac:(rewrite length_map;exact(eq_sym(counts psi)))).
  - etransitivity;[exact equal|].
    exact(StoredIndexBase.indices C M H env cval datum clause(syntax datum recorded)m psi (map(fun a=>interp cval env phi (SourceNodeValuation.trueVal C M H cval env phi ctx base xs(SourcePosTree.ancestor t))(readAt dep a))(keyArgs(SourcePosTree.key t)))_ base bound
      ltac:(rewrite length_map;exact(eq_sym(counts psi)))).
Qed.
Theorem all_width:forall ops t phi base xs rho,
  let datum:=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t))in
  let psi:=UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))in
  let dep:=hiAt ctx(length(SourcePosTree.ancestor t))in
  SourceNodeRuns.Runs ops env ctx t->ctxNumParams ctx<=length xs->
  Forall(SourceFrame.Frame dep)(keyArgs(SourcePosTree.key t))->
  HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles dep(ctxNumParams ctx)dep)rho
    (SourceNodeValuation.trueVal C M H cval env phi ctx base xs(SourcePosTree.ancestor t))->
  StoredLfpDatum.width datum=StoredLfpDatum.members datum->forall m,m<StoredLfpDatum.width datum->
  StoredLfpDatum.indices C M H datum psi
    (HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi dep rho(keyArgs(SourcePosTree.key t)))base)m=
    StoredLfpDatum.indices C M H datum psi(SourceNodeList.nodeFrame C M H cval env ctx phi base xs t)m.
Proof.
  intros ops t phi base xs rho datum psi dep run prefix frames agree width m bound.
  apply(member ops t phi base xs rho run prefix frames agree m);rewrite width in bound;exact bound.
Qed.
End Agreement.
End SourceNodeIndexAgreement.
Print Assumptions SourceNodeIndexAgreement.all_width.
