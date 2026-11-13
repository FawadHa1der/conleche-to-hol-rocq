(** Uniform reflection for every actual ancestor context in the full
    positivity forest. Group typing comes from executed old-model calls;
    cached visits restart at the independently reflected root context. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  CoreReduction CoreKnot SourceFrame SourceClaims SourceVariableBindings SourceOpenBindings
  NestedPosDeriv SourcePosTree SourceStackBindings SourceNodeMetadata SourceNodeReadiness SourceNodeReadyMotive
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading StoredContainerCoverage
  StoredContainerGroup StoredDerivedGroup StoredFrameLevels SourceModelExtension
  SourceIndependentContextReflection SourceNestedGroupReflection.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeContextReflection.
Import BlockInstallation BlockPositivity NestedPositivity CoreReduction CoreKnot.
Section Reflection.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(next:Env)(nextval:Name->(Name->nat)->V)
  (phi:Name->nat)(mode:CheckMode)(ctx:NestCtx)(root:list Expr).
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
Hypothesis normal_calls:forall f d e nf,opWhnf(opsAt mode f)env d e=ret nf->SourceClaims.Red env model phi d e nf.
Hypothesis root_depth:length root=hiAt ctx 0.
Hypothesis root_reflection:SourceIndependentContextReflection.Reflect env next cval nextval phi root.
Definition Ready prog:=SourceIndependentContextReflection.Reflect env next cval nextval phi(SourceStackBindings.vars ctx root prog).
Lemma root_ready:Ready[].
Proof. unfold Ready;rewrite SourceStackBindings.empty;exact root_reflection. Qed.
Theorem frame:forall fuel prog us ds grp ts,
  PosD(opsAt mode fuel)env ctx(NestedPositivity.frame prog us ds grp)ts->Ready prog->
  SourceOpenBindings.Bound(SourceStackBindings.vars ctx root prog)->
  Forall(SourceVariableBindings.Known(SourceStackBindings.vars ctx root prog))ds->
  Forall(SourceFrame.Frame(length(SourceStackBindings.vars ctx root prog)))ds->
  Ready(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog).
Proof.
  intros fuel prog us ds grp ts deriv reflected bound known frames.
  set(vars:=SourceStackBindings.vars ctx root prog)in *.
  assert(depth:length vars=hiAt ctx(length prog))by(apply SourceStackBindings.depth;exact root_depth).
  destruct(StoredDerivedGroup.derived C M H env ctx cval presentations cover _ _ _ _ _ _ deriv)as[datum[recorded group]].
  destruct(SourceNodeMetadata.parts _ _ _ _ _ _ _ _ deriv)as[cs[container[collected[[out inferred]walked]]]].
  destruct(StoredFrameLevels.checked C M H env ctx cval datum(syntax datum recorded)(readings datum recorded)
    (StoredContainerCoverage.block_metadata env ctx blocks cover datum recorded)
    (StoredContainerCoverage.find_matches env ctx blocks cover)_ _ _ _ _ cs _ _ _ _ group container collected walked)
    as[lps[unique[arity[counts[common rows]]]]].
  unfold Ready;rewrite(SourceStackBindings.frame ctx root prog us ds grp
    (StoredContainerGroup.instantiated _ _ _ _ _ _ group));rewrite <-(SourceStackBindings.length_vars ctx root prog);fold vars.
  apply(SourceNestedGroupReflection.extended C M H env model next nextval phi mode ctx datum growth
    (StoredContainerCoverage.clauses C M H cval presentations datum recorded)(signatures datum recorded)(syntax datum recorded)
    (StoredContainerCoverage.find_matches env ctx blocks cover)infer_calls defeq_calls eager_calls
    vars us ds grp lps fuel out).
  - rewrite depth;exact group.
  - exact common.
  - exact counts.
  - exact frames.
  - exact known.
  - rewrite depth;exact inferred.
  - exact reflected.
Qed.
Theorem derived:forall fuel j trees,PosD(opsAt mode fuel)env ctx j trees->
  SourceNodeReadyMotive.Result ctx root Ready j trees.
Proof.
  intros fuel j trees deriv;exact(SourceNodeReadiness.derived C M H env model phi(opsAt mode fuel)ctx root
    presentations cover syntax readings Ready root_ready(frame fuel)root_depth(normal_calls fuel)j trees deriv).
Qed.
End Reflection.
End SourceNodeContextReflection.
Print Assumptions SourceNodeContextReflection.derived.
