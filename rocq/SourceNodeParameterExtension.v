(** Executed old-model inference types the actual node arguments after
    reflecting a satisfied installed-model context. Model growth then
    identifies the two parameter vectors without a global reader oracle. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockInstall BlockPositivity CoreReduction CoreKnot OpenTyping HoleMono SourceFrame SourceClaims
  SourceVariableBindings SourceOpenBindings NestedSubstitutionReading SourceModelExtension
  SourceIndependentContextReflection StoredLfpDatum StoredFormerSignature StoredFormerSyntax
  StoredConstructorReading StoredContainerCoverage SourcePosTree SourceNodeRuns SourceNodeList SourceNodeParameters.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeParameterExtension.
Import BlockInstallation BlockPositivity CoreReduction CoreKnot OpenTyping.
Section Extension.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(next:Env)(nextval:Name->(Name->nat)->V)
  (phi:Name->nat)(mode:CheckMode)(ctx:NestCtx)(own:StoredLfpDatum.Data V).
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
Theorem checked:forall fuel t vars rho base,
  let datum:=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t))in
  let psi:=UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))in
  SourceNodeRuns.Runs(opsAt mode fuel)env ctx t->length vars=hiAt ctx(length(SourcePosTree.ancestor t))->
  SourceOpenBindings.Bound vars->Forall(SourceVariableBindings.Known vars)(keyArgs(SourcePosTree.key t))->
  SourceIndependentContextReflection.Reflect env next cval nextval phi vars->
  Sat nextval next phi(SourceVariableBindings.ContextOf vars)rho->
  StoredLfpDatum.ParameterSat C M H datum psi
    (HoleMonotonicity.consList(NestedSubstitutionReading.readValues nextval next phi(length vars)rho(keyArgs(SourcePosTree.key t)))base) /\
  NestedSubstitutionReading.readValues nextval next phi(length vars)rho(keyArgs(SourcePosTree.key t))=
    NestedSubstitutionReading.readValues cval env phi(length vars)rho(keyArgs(SourcePosTree.key t)) /\
  Forall(fun a=>WellDenoted cval env phi rho(readAt(length vars)a))(keyArgs(SourcePosTree.key t)).
Proof.
  intros fuel t vars rho base datum psi run depth bound known reflect sat.
  destruct(SourceNodeParameters.checked C M H env model phi mode ctx own presentations cover signatures syntax readings
    infer_calls defeq_calls eager_calls fuel t vars rho base run depth bound known(reflect rho sat))as[parameters arguments].
  assert(equal:NestedSubstitutionReading.readValues nextval next phi(length vars)rho(keyArgs(SourcePosTree.key t))=
    NestedSubstitutionReading.readValues cval env phi(length vars)rho(keyArgs(SourcePosTree.key t))).
  { unfold NestedSubstitutionReading.readValues;apply map_ext_in;intros a inside.
    exact(proj1(SourceModelExtension.denotation env cval next nextval growth _ phi rho
      (proj1(Forall_forall _ _)arguments a inside))). }
  split;[rewrite equal;exact parameters|exact(conj equal arguments)].
Qed.
End Extension.
End SourceNodeParameterExtension.
Print Assumptions SourceNodeParameterExtension.checked.
