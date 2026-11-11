(** The selected stored family is satisfied at the actual node frame,
    including cached nodes whose executed inference used the root stack. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockInstall BlockPositivity CoreReduction CoreKnot OpenTyping HoleMono SourceFrame SourceClaims
  SourceVariableBindings SourceOpenBindings StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading StoredContainerCoverage
  SourcePosTree SourceNodeRuns SourceNodeList SourceNodeParameters SourceNodeValuation SourceNodeAncestorFrame SourceStackBindings SourceNodeBindingMotive SourceNodeContextMotive.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeTrueParameters.
Import BlockInstallation BlockPositivity CoreReduction CoreKnot OpenTyping.
Section Parameters.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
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
Theorem checked:forall fuel t root base xs,
  let datum:=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t))in
  let psi:=UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))in
  SourceNodeRuns.Runs(opsAt mode fuel)env ctx t->length root=hiAt ctx 0->ctxNumParams ctx<=length xs->
  SourceNodeBindingMotive.Node ctx root t->
  SourceNodeContextMotive.Node cval env phi ctx root(SourceNodeValuation.trueVal C M H cval env phi ctx base xs)t->
  StoredLfpDatum.ParameterSat C M H datum psi(SourceNodeList.nodeFrame C M H cval env ctx phi base xs t).
Proof.
  intros fuel t root base xs datum psi run depth count[bound known][closed satisfied].
  set(vars:=SourceStackBindings.vars ctx root(SourcePosTree.ancestor t))in *.
  assert(size:length vars=hiAt ctx(length(SourcePosTree.ancestor t)))by(apply SourceStackBindings.depth;exact depth).
  pose proof(proj1(SourceNodeParameters.checked C M H env model phi mode ctx own presentations cover signatures syntax readings
    infer_calls defeq_calls eager_calls fuel t vars _ base run size bound known satisfied))as fit.
  assert(frames:Forall(SourceFrame.Frame(hiAt ctx(length(SourcePosTree.ancestor t))))(keyArgs(SourcePosTree.key t))).
  { rewrite <-size;apply Forall_forall;intros e inside;apply(SourceVariableBindings.known_frame vars e).
    - intros i ty found;destruct(bound i(EFVar i ty)found)as[actual[equal[frame _]]];inversion equal;subst actual;exact frame.
    - exact(proj1(Forall_forall _ _)known e inside).
    - exact(proj1(proj1(Forall_forall _ _)(proj2(proj2(proj2 run)))e inside)). }
  rewrite(SourceNodeAncestorFrame.reading C M H TupleExt cval env ctx phi base xs t count(proj1(proj2(proj2 run)))frames).
  rewrite size in fit;exact fit.
Qed.
End Parameters.
End SourceNodeTrueParameters.
Print Assumptions SourceNodeTrueParameters.checked.
