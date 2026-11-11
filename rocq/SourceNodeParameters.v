(** The actual listed node's executed frame-head inference supplies its
    typed stored parameters. Counts, common levels, family selection and
    the inference call are derived from the source derivation. Only the
    source ancestor context's bindings and satisfaction remain inputs. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockInstall BlockPositivity CoreReduction CoreKnot OpenTyping HoleMono SourceFrame SourceClaims
  SourceVariableBindings SourceOpenBindings NestedPosDeriv NestedSubstitutionReading
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading StoredContainerCoverage
  StoredContainerGroup StoredGroupCoordinates StoredParameterBase SourceNestedFrameParameters
  SourcePosTree SourceNodeRuns SourceNodeList SourceCanonicalNodeGroup SourceNodeMetadata.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeParameters.
Import BlockInstallation BlockPositivity CoreReduction CoreKnot OpenTyping.
Section Parameters.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(ctx:NestCtx)(own:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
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
  Sat cval env phi(SourceVariableBindings.ContextOf vars)rho->
  StoredLfpDatum.ParameterSat C M H datum psi
    (HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi(length vars)rho(keyArgs(SourcePosTree.key t)))base) /\
  Forall(fun a=>WellDenoted cval env phi rho(readAt(length vars)a))(keyArgs(SourcePosTree.key t)).
Proof.
  intros fuel t vars rho base datum psi run depth bound known sat.
  destruct(SourceCanonicalNodeGroup.selected C M H env ctx cval own presentations cover _ t run)as[selected[recorded group]].
  fold datum in selected,recorded,group.
  pose proof(StoredContainerCoverage.clauses C M H cval presentations datum recorded)as clause.
  destruct(SourceNodeMetadata.checked C M H env ctx cval own presentations cover syntax readings _ t run)
    as[lps[unique[arity[counts[common[key_levels[group_levels[out inferred]]]]]]]].
  fold datum in counts,common;rewrite <-depth in group,inferred.
  assert(frames:Forall(SourceFrame.Frame(length vars))(keyArgs(SourcePosTree.key t))).
  { apply Forall_forall;intros e inside;apply(SourceVariableBindings.known_frame vars e).
    - intros i ty found;destruct(bound i(EFVar i ty)found)as[actual[equal[frame _]]];inversion equal;subst actual;exact frame.
    - exact(proj1(Forall_forall _ _)known e inside).
    - pose proof(proj2(proj2(proj2 run)))as scoped.
      exact(proj1(proj1(Forall_forall _ _)scoped e inside)). }
  destruct(SourceNestedFrameParameters.checked C M H env model phi mode ctx datum clause(signatures datum recorded)(syntax datum recorded)
    infer_calls defeq_calls eager_calls vars _ _ _ lps fuel out group common counts frames known inferred rho sat)as[satisfied arguments].
  split;[|exact arguments].
  unfold psi;rewrite key_levels.
  destruct(StoredGroupCoordinates.member V datum(keyName(SourcePosTree.key t))
    (StoredContainerCoverage.names_length C M H cval presentations datum recorded)
    ltac:(apply(StoredContainerGroup.complete _ _ _ _ _ _ group);exact(proj1(proj2 run))))as[member name].
  apply(StoredParameterBase.rebase C M H env cval datum clause(signatures datum recorded)(syntax datum recorded)
    (StoredGroupCoordinates.index datum(keyName(SourcePosTree.key t)))_ _ rho base member).
  - unfold NestedSubstitutionReading.readValues;rewrite length_map;exact(eq_sym(counts _)).
  - exact satisfied.
Qed.
End Parameters.
End SourceNodeParameters.
Print Assumptions SourceNodeParameters.checked.
