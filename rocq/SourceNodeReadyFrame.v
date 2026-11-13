(** The full frame case of node-context propagation. Actual stored raw
    constructor signatures supply each crest's bindings; growing a frame
    appends exactly the computed annotated stack variables. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax BlockInstall BlockPositivity
  SourceFrame SourceVariableBindings SourceOpenBindings NestedPosDeriv NestedSourceBindings
  StoredLfpDatum StoredFormerSyntax StoredConstructorReading StoredContainerCoverage StoredContainerGroup
  StoredDerivedGroup StoredGroupConstructors StoredNestedBindings SourceStackBindings SourceNodeReadyMotive.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeReadyFrame.
Import BlockInstallation BlockPositivity NestedPositivity.
Section Frame.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(env:Env)(ctx:NestCtx)(cval:Name->(Name->nat)->V)(root:list Expr)(ops:CheckerOps).
Variable presentations:StoredContainerCoverage.Presentations C M H cval.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Variable Ready:list NestHole->Prop.
Hypothesis ready_frame:forall prog us ds grp ts,
  PosD ops env ctx(NestedPositivity.frame prog us ds grp)ts->Ready prog->
  SourceOpenBindings.Bound(SourceStackBindings.vars ctx root prog)->
  Forall(SourceVariableBindings.Known(SourceStackBindings.vars ctx root prog))ds->
  Forall(SourceFrame.Frame(length(SourceStackBindings.vars ctx root prog)))ds->
  Ready(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog).
Hypothesis root_depth:length root=hiAt ctx 0.
Theorem frame:forall prog us ds grp cs ts,
  groupCtors ctx(length ds)(map fst grp)=Some cs->PosD ops env ctx(NestedPositivity.frame prog us ds grp)ts->
  SourceNodeReadyMotive.Rows ctx root Ready(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog)
    (hiAt ctx(length prog)+length grp)us ds(map fst grp)(grpHoles(hiAt ctx(length prog))grp)cs ts->
  SourceNodeReadyMotive.Frame ctx root Ready prog ds ts.
Proof.
  intros prog us ds grp cs ts collected deriv ih ready bound known frames.
  set(vars:=SourceStackBindings.vars ctx root prog)in *.
  assert(depth:length vars=hiAt ctx(length prog))by(apply SourceStackBindings.depth;exact root_depth).
  destruct(StoredDerivedGroup.derived C M H env ctx cval presentations cover ops prog us ds grp ts deriv)
    as[datum[recorded group]].
  pose proof(StoredContainerCoverage.block_metadata env ctx blocks cover datum recorded)as metadata.
  pose proof(StoredContainerCoverage.find_matches env ctx blocks cover)as lookup.
  pose proof(SourceStackBindings.frame ctx root prog us ds grp
    (StoredContainerGroup.instantiated _ _ _ _ _ _ group))as extended.
  rewrite <-(SourceStackBindings.length_vars ctx root prog)in extended;fold vars in extended.
  assert(grown:SourceOpenBindings.Bound(vars++grpHoles(length vars)grp)).
  { apply NestedSourceBindings.append;[exact bound|].
    apply(StoredNestedBindings.rows env cval ctx datum(syntax datum recorded)lookup vars us ds grp);
      [rewrite depth;exact group|exact frames|exact known]. }
  apply ih.
  - exact(ready_frame prog us ds grp ts deriv ready bound known frames).
  - rewrite extended,length_app,NestedSourceBindings.holes_length,depth;reflexivity.
  - rewrite extended;exact grown.
  - intros cv nf crest member run.
    destruct(StoredGroupConstructors.origin C M H env ctx datum(readings datum recorded)metadata
      (hiAt ctx(length prog))us ds grp cs group collected cv nf member)as[c[j[cb[jb stored]]]].
    rewrite <-depth in run.
    destruct(StoredNestedBindings.crest C M H env cval ctx datum(syntax datum recorded)lookup
      vars us ds grp c j cv(length ds)nf crest ltac:(rewrite depth;exact group)stored bound frames known run)
      as[bindings[framed crest_known]].
    rewrite extended,<-depth;exact(conj framed crest_known).
Qed.
End Frame.
End SourceNodeReadyFrame.
Print Assumptions SourceNodeReadyFrame.frame.
