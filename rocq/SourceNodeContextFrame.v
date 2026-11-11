(** An executed source frame extends satisfaction of its actual ancestor
    context to all computed group holes. Parameter fitting comes from
    the real head-inference call and stored common universe metadata. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  CoreReduction CoreKnot OpenTyping SourceFrame SourceClaims SourceVariableBindings HoleMono GeneratedPrefixClosed
  NestedPosDeriv StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredFormerLevels StoredConstructorReading
  StoredContainerCoverage StoredContainerGroup StoredDerivedGroup StoredFrameLevels SourceNestedFrameParameters
  SourceStackBindings SourceNodeReadback SourceNodeValuation SourceNodeMetadata SourceActualGroupContext SourceStackSatisfaction.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeContextFrame.
Import BlockInstallation BlockPositivity NestedPositivity CoreReduction CoreKnot OpenTyping.
Section Frame.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(ctx:NestCtx)(base:nat->V)(xs:list V)(root:list Expr).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs).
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
Theorem extended:forall fuel prog us ds grp ts,
  PosD(opsAt mode fuel)env ctx(frame prog us ds grp)ts->
  length root=hiAt ctx 0->ctxNumParams ctx<=length xs->
  Forall GeneratedPrefixClosed.Closed(ctxParams ctx)->SourceNodeReadback.ClosedStack prog->
  Forall(SourceFrame.Frame(hiAt ctx(length prog)))ds->
  Forall(SourceVariableBindings.Known(SourceStackBindings.vars ctx root prog))ds->
  Sat cval env phi(SourceVariableBindings.ContextOf(SourceStackBindings.vars ctx root prog))(trueVal prog)->
  let grown:=rev(grpNews us ds(hiAt ctx(length prog))grp)++prog in
  Sat cval env phi(SourceVariableBindings.ContextOf(SourceStackBindings.vars ctx root grown))(trueVal grown).
Proof.
  intros fuel prog us ds grp ts deriv depth count parameters stack frames known sat grown.
  destruct(StoredDerivedGroup.derived C M H env ctx cval presentations cover _ _ _ _ _ _ deriv)as[datum[recorded group]].
  destruct(SourceNodeMetadata.parts _ _ _ _ _ _ _ _ deriv)as[cs[container[collected[[out inferred]walked]]]].
  destruct(StoredFrameLevels.checked C M H env ctx cval datum(syntax datum recorded)(readings datum recorded)
    (StoredContainerCoverage.block_metadata env ctx blocks cover datum recorded)
    (StoredContainerCoverage.find_matches env ctx blocks cover)_ _ _ _ _ cs _ _ _ _ group container collected walked)
    as[lps[unique[arity[counts[common rows]]]]].
  pose proof(StoredContainerCoverage.clauses C M H cval presentations datum recorded)as clause.
  assert(size:length(SourceStackBindings.vars ctx root prog)=hiAt ctx(length prog))by(apply SourceStackBindings.depth;exact depth).
  destruct(SourceNestedFrameParameters.checked C M H env model phi mode ctx datum clause(signatures datum recorded)(syntax datum recorded)
    infer_calls defeq_calls eager_calls(SourceStackBindings.vars ctx root prog)us ds grp lps fuel out
    ltac:(rewrite size;exact group)common counts ltac:(rewrite size;exact frames)known ltac:(rewrite size;exact inferred)(trueVal prog)sat)
    as[fit arguments].
  rewrite size in fit,arguments.
  unfold grown;apply(SourceStackSatisfaction.extend C M H cval env phi ctx base xs root _ prog depth count parameters stack);[|exact sat].
  apply(SourceActualGroupContext.typed C M H env model phi ctx datum base xs
    (StoredContainerCoverage.find_matches env ctx blocks cover)clause(signatures datum recorded)(syntax datum recorded)(levels datum recorded)
    prog us ds grp lps(trueVal prog)group).
  - intros m cv caps bound found;destruct(common m bound)as[other[info[entry declared]]].
    rewrite found in entry;inversion entry;subst other info;exact declared.
  - exact frames.
  - intros a inside;exact(proj1(Forall_forall _ _)arguments a inside).
  - symmetry;apply counts.
  - exact fit.
Qed.
End Frame.
End SourceNodeContextFrame.
Print Assumptions SourceNodeContextFrame.extended.
