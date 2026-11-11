(** A hole in an actual ancestor stack reads the LFP fibre of its
    computed owner's selected family. Source group metadata determines
    its member coordinate and universe instance. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare BlockPositivity
  OpenTyping HoleMono SpineModel TupleTower SourceFrame GeneratedPrefixClosed NestedSubstitutionReading
  StoredLfpDatum StoredFormerSyntax StoredFormerLevels StoredConstructorReading StoredContainerCoverage StoredContainerGroup
  StoredGroupCoordinates StoredNamedFittedLeaf NestedPosDeriv SourcePosTree SourceNodeRuns SourceNodeList SourceNodeMetadata
  SourceCanonicalNodeGroup SourceNodeReadback SourceNodeValuation SourceNodeAncestorFrame SourceNodeOwners SourceNodeHoleReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeHoleLeaf.
Import BlockPositivity NestedPositivity OpenTyping.
Section Leaf.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(own:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Variable presentations:StoredContainerCoverage.Presentations C M H cval.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Hypothesis levels:forall datum,In datum blocks->StoredFormerLevels.Holds env cval datum.
Theorem reading:forall ops t phi base xs prog i h,
  let datum:=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t))in
  let psi:=UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))in
  let rho:=SourceNodeList.nodeFrame C M H cval env ctx phi base xs t in
  let m:=StoredGroupCoordinates.index datum(keyName(holeKey h))in
  SourceNodeRuns.Runs ops env ctx t->ctxNumParams ctx<=length xs->
  Forall GeneratedPrefixClosed.Closed(ctxParams ctx)->SourceNodeReadback.ClosedStack prog->
  nth_error(rev prog)i=Some h->length(SourcePosTree.ancestor t)<=i->
  (exists prefix,prog=prefix++SourcePosTree.ancestor t)->In h(SourceNodeOwners.group ctx t)->
  Forall(SourceFrame.Frame(hiAt ctx(length(SourcePosTree.ancestor t))))(keyArgs(SourcePosTree.key t))->
  StoredLfpDatum.ParameterSat C M H datum psi rho->
  m<StoredLfpDatum.members datum /\forall is,
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi rho
    (StoredLfpDatum.indexFields datum m psi)is->
  SpineModel.apps(SourceNodeValuation.trueVal C M H cval env phi ctx base xs prog(hiAt ctx(length prog)-1-hiAt ctx i))is=
    P.app C M(StoredLfpDatum.carrier C M H datum psi rho m)(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)is).
Proof.
  intros ops t phi base xs prog i h datum psi rho m run count params closed found before suffix belongs frames sat.
  destruct(SourceCanonicalNodeGroup.selected C M H env ctx cval own presentations cover ops t run)as[_[recorded group]].
  fold datum in recorded,group.
  destruct(SourceNodeMetadata.checked C M H env ctx cval own presentations cover syntax readings ops t run)
    as[lps[unique[arity[counts[common[key_levels[group_levels rest]]]]]]].
  fold datum in counts,common.
  unfold SourceNodeOwners.group,grpNews in belongs;apply in_map_iff in belongs as[p[equal inside]].
  subst h;cbn[holeKey keyName keyArgs keyLevels]in m|-*.
  destruct(StoredGroupCoordinates.member V datum(fst p)
    (StoredContainerCoverage.names_length C M H cval presentations datum recorded)
    ltac:(apply(StoredContainerGroup.complete _ _ _ _ _ _ group);apply in_map;exact inside))as[bound name].
  fold m in bound,name;split;[exact bound|intros is fit].
  rewrite(SourceNodeHoleReading.application C M H cval env phi ctx base xs prog(SourcePosTree.ancestor t)i
    _ count params closed found before suffix frames).
  cbn[holeKey keyName keyLevels keyArgs].
  destruct(common m bound)as[cv[caps[lookup declared]]].
  assert(nodeframe:rho=HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi
    (hiAt ctx(length(SourcePosTree.ancestor t)))(SourceNodeValuation.trueVal C M H cval env phi ctx base xs(SourcePosTree.ancestor t))
    (keyArgs(SourcePosTree.key t)))base).
  { exact(SourceNodeAncestorFrame.reading C M H TupleExt cval env ctx phi base xs t count(proj1(proj2(proj2 run)))frames). }
  rewrite nodeframe in sat,fit|-*.
  rewrite <-name.
  assert(psilevel:psi=UniverseCompare.substFn phi(cv_lparams cv)(keyLevels(SourcePosTree.key t))).
  { unfold psi;rewrite key_levels,declared;reflexivity. }
  rewrite psilevel in sat,fit|-*.
  exact(StoredNamedFittedLeaf.reading C M H env model datum
    (StoredContainerCoverage.clauses C M H cval presentations datum recorded)(levels datum recorded)
    m cv caps phi(keyLevels(SourcePosTree.key t))(keyArgs(SourcePosTree.key t))
    (hiAt ctx(length(SourcePosTree.ancestor t)))_ base bound lookup ltac:(rewrite declared;exact arity)
    ltac:(symmetry;apply counts)sat is fit).
Qed.
End Leaf.
End SourceNodeHoleLeaf.
Print Assumptions SourceNodeHoleLeaf.reading.
