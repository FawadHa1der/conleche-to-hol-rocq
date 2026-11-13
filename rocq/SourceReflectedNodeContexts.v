(** The complete executed positivity forest has satisfying contexts in
    the constructor model at its actual read-back valuations. The
    induction uses old-model checker soundness and pointwise reflection;
    it never assumes soundness of pinned operations in the new model. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  CoreReduction CoreKnot SourceFrame SourceClaims SourceVariableBindings SourceOpenBindings
  NestedPosDeriv SourcePosTree SourceStackBindings SourceNodeMetadata SourceNodeReadiness SourceNodeReadyMotive
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredFormerLevels StoredConstructorReading StoredContainerCoverage
  StoredContainerGroup StoredDerivedGroup StoredFrameLevels SourceModelExtension GeneratedPrefixClosed
  SourceNodeReadback SourceNodeValuation SourceNodeScopes SourceStackSatisfaction SourceNestedFrameParameters
  SourceIndependentContextReflection SourceNodeContextReflection SourceReflectedGroupContext.
Import ListNotations.
Unset Implicit Arguments.
Module SourceReflectedNodeContexts.
Import BlockInstallation BlockPositivity NestedPositivity CoreReduction CoreKnot.
Section Contexts.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(next:Env)(nextval:Name->(Name->nat)->V)
  (phi:Name->nat)(mode:CheckMode)(ctx:NestCtx)(base:nat->V)(xs:list V)(root:list Expr).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H nextval next phi ctx base xs).
Hypothesis growth:SourceModelExtension.Holds env cval next nextval.
Variable presentations:StoredContainerCoverage.Presentations C M H cval.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis signatures:forall datum,In datum blocks->StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis levels:forall datum,In datum blocks->StoredFormerLevels.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Hypothesis infer_calls:forall f d e ty,infer(pureKnot mode f)env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis defeq_calls:forall f d a b,defeq(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall f d a b,defeqE(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis normal_calls:forall f d e nf,opWhnf(opsAt mode f)env d e=ret nf->SourceClaims.Red env model phi d e nf.
Hypothesis root_depth:length root=hiAt ctx 0.
Hypothesis prefix_count:ctxNumParams ctx<=length xs.
Hypothesis parameters:Forall GeneratedPrefixClosed.Closed(ctxParams ctx).
Definition Ready prog:=
  SourceIndependentContextReflection.Reflect env next cval nextval phi(SourceStackBindings.vars ctx root prog) /\
  SourceNodeReadback.ClosedStack prog /\
  Sat nextval next phi(SourceVariableBindings.ContextOf(SourceStackBindings.vars ctx root prog))(trueVal prog).
Hypothesis root_ready:Ready[].
Theorem frame:forall fuel prog us ds grp ts,
  PosD(opsAt mode fuel)env ctx(NestedPositivity.frame prog us ds grp)ts->Ready prog->
  SourceOpenBindings.Bound(SourceStackBindings.vars ctx root prog)->
  Forall(SourceVariableBindings.Known(SourceStackBindings.vars ctx root prog))ds->
  Forall(SourceFrame.Frame(length(SourceStackBindings.vars ctx root prog)))ds->
  Ready(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog).
Proof.
  intros fuel prog us ds grp ts deriv[reflected[stack satisfied]]bound known frames.
  set(vars:=SourceStackBindings.vars ctx root prog)in *.
  assert(depth:length vars=hiAt ctx(length prog))by(apply SourceStackBindings.depth;exact root_depth).
  split.
  - exact(SourceNodeContextReflection.frame C M H env model next nextval phi mode ctx root growth presentations cover
      signatures syntax readings infer_calls defeq_calls eager_calls root_depth fuel prog us ds grp ts deriv reflected bound known frames).
  - split.
    + apply SourceNodeScopes.group_stack;[exact stack|].
      apply Forall_forall;intros a inside;exact(proj1(proj2(proj1(Forall_forall _ _)frames a inside))).
    + destruct(StoredDerivedGroup.derived C M H env ctx cval presentations cover _ _ _ _ _ _ deriv)as[datum[recorded group]].
      destruct(SourceNodeMetadata.parts _ _ _ _ _ _ _ _ deriv)as[cs[container[collected[[out inferred]walked]]]].
      destruct(StoredFrameLevels.checked C M H env ctx cval datum(syntax datum recorded)(readings datum recorded)
        (StoredContainerCoverage.block_metadata env ctx blocks cover datum recorded)
        (StoredContainerCoverage.find_matches env ctx blocks cover)_ _ _ _ _ cs _ _ _ _ group container collected walked)
        as[lps[unique[arity[counts[common rows]]]]].
      pose proof(StoredContainerCoverage.clauses C M H cval presentations datum recorded)as clause.
      destruct(SourceNestedFrameParameters.checked C M H env model phi mode ctx datum clause(signatures datum recorded)(syntax datum recorded)
        infer_calls defeq_calls eager_calls vars us ds grp lps fuel out
        ltac:(rewrite depth;exact group)common counts frames known ltac:(rewrite depth;exact inferred)
        (trueVal prog)(reflected _ satisfied))as[fit arguments].
      rewrite depth in fit,arguments.
      apply(SourceStackSatisfaction.extend C M H nextval next phi ctx base xs root _ prog root_depth prefix_count parameters stack);[|exact satisfied].
      apply(SourceReflectedGroupContext.typed C M H env model next nextval phi ctx datum base xs growth
        (StoredContainerCoverage.find_matches env ctx blocks cover)clause(signatures datum recorded)(syntax datum recorded)(levels datum recorded)
        prog us ds grp lps(trueVal prog)group).
      * intros m cv caps member found;destruct(common m member)as[other[info[entry declared]]].
        rewrite found in entry;inversion entry;subst other info;exact declared.
      * rewrite <-depth;exact frames.
      * intros a inside;exact(proj1(Forall_forall _ _)arguments a inside).
      * symmetry;apply counts.
      * exact fit.
Qed.
Theorem derived:forall fuel j trees,PosD(opsAt mode fuel)env ctx j trees->
  SourceNodeReadyMotive.Result ctx root Ready j trees.
Proof.
  intros fuel j trees deriv;exact(SourceNodeReadiness.derived C M H env model phi(opsAt mode fuel)ctx root
    presentations cover syntax readings Ready root_ready(frame fuel)root_depth(normal_calls fuel)j trees deriv).
Qed.
End Contexts.
End SourceReflectedNodeContexts.
Print Assumptions SourceReflectedNodeContexts.derived.
