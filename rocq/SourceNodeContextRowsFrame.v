(** The full frame case of node-context propagation. Actual stored raw
    constructor signatures supply each crest's bindings; growing a frame
    appends exactly the computed annotated stack variables. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  SourceFrame SourceClaims SourceVariableBindings SourceOpenBindings NestedPosDeriv NestedSourceBindings
  StoredLfpDatum StoredFormerSyntax StoredConstructorReading StoredContainerCoverage StoredContainerGroup
  StoredDerivedGroup StoredGroupConstructors StoredNestedBindings SourceStackBindings SourceNodeBindingMotive SourceNodeContextMotive SourceNodeContextFrame SourceNodeValuation SourceNodeReadback SourceNodeScopes GeneratedPrefixClosed CoreReduction CoreKnot StoredFormerSignature StoredFormerLevels.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeContextRowsFrame.
Import BlockInstallation BlockPositivity NestedPositivity CoreReduction CoreKnot.
Section Frame.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(ctx:NestCtx)(base:nat->V)(xs:list V)(root:list Expr).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs).
Hypothesis prefix_count:ctxNumParams ctx<=length xs.
Hypothesis parameters:Forall GeneratedPrefixClosed.Closed(ctxParams ctx).
Hypothesis infer_calls:forall f d e ty,infer(pureKnot mode f)env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis defeq_calls:forall f d a b,defeq(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall f d a b,defeqE(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Variable presentations:StoredContainerCoverage.Presentations C M H cval.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis signatures:forall datum,In datum blocks->StoredFormerSignature.Holds C M H datum cval.
Hypothesis levels:forall datum,In datum blocks->StoredFormerLevels.Holds env cval datum.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Hypothesis root_depth:length root=hiAt ctx 0.
Theorem frame:forall fuel prog us ds grp cs ts,
  groupCtors ctx(length ds)(map fst grp)=Some cs->PosD(opsAt mode fuel)env ctx(NestedPositivity.frame prog us ds grp)ts->
  SourceNodeContextMotive.Rows cval env phi ctx root trueVal(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog)
    (hiAt ctx(length prog)+length grp)us ds(map fst grp)(grpHoles(hiAt ctx(length prog))grp)cs ts->
  SourceNodeContextMotive.Frame cval env phi ctx root trueVal prog ds ts.
Proof.
  intros fuel prog us ds grp cs ts collected deriv ih ready bound known frames.
  set(vars:=SourceStackBindings.vars ctx root prog)in *.
  assert(depth:length vars=hiAt ctx(length prog))by(apply SourceStackBindings.depth;exact root_depth).
  destruct(StoredDerivedGroup.derived C M H env ctx cval presentations cover(opsAt mode fuel)prog us ds grp ts deriv)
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
  - destruct ready as[stack satisfied];split.
    + apply SourceNodeScopes.group_stack;[exact stack|].
      apply Forall_forall;intros a inside;exact(proj1(proj2(proj1(Forall_forall _ _)frames a inside))).
    + apply(SourceNodeContextFrame.extended C M H env model phi mode ctx base xs root presentations cover
        signatures syntax levels readings infer_calls defeq_calls eager_calls fuel prog us ds grp ts deriv
        root_depth prefix_count parameters stack);[rewrite <-depth;exact frames|exact known|exact satisfied].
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
End SourceNodeContextRowsFrame.
Print Assumptions SourceNodeContextRowsFrame.frame.
