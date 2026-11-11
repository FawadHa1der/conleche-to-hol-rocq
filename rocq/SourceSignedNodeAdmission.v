(** The persistent source foundation supplies the complete width of the
    family actually selected at a reached node. All-component admission
    therefore has no separate width or index-agreement premise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockInstall BlockPositivity CoreReduction CoreKnot SourceClaims StoredLfpDatum StoredContainerCoverage
  StoredPresentationVisibility SourceSignedContext SourcePosTree SourceNodeRuns SourceNodeList
  SourceCanonicalNodeGroup SourceNodeBindingMotive SourceNodeAdmission.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSignedNodeAdmission.
Import BlockInstallation BlockPositivity CoreReduction CoreKnot.
Section Admission.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(ctx:NestCtx)(own:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Variable foundation:SourceSignedContext.Holds C M H env cval ctx.
Let presentations:=StoredPresentationVisibility.presentations C M H env cval
  (SourceSignedContext.recorded C M H env cval ctx foundation).
Let blocks:=StoredContainerCoverage.blocks C M H cval presentations.
Hypothesis infer_calls:forall f d e ty,infer(pureKnot mode f)env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis defeq_calls:forall f d a b,defeq(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall f d a b,defeqE(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Theorem checked:forall root base xs fuel t rho,
  let datum:=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t))in
  let psi:=UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))in
  SourceNodeRuns.Runs(opsAt mode fuel)env ctx t->length root=hiAt ctx 0->ctxNumParams ctx<=length xs->
  SourceNodeBindingMotive.Node ctx root t->SourceNodeAdmission.Witness C M H env model phi ctx root base xs t rho->
  StoredLfpDatum.ParameterSat C M H datum psi rho /\forall c,c<StoredLfpDatum.width datum->
    StoredLfpDatum.indices C M H datum psi rho c=
      StoredLfpDatum.indices C M H datum psi(SourceNodeList.nodeFrame C M H cval env ctx phi base xs t)c.
Proof.
  intros root base xs fuel t rho datum psi run depth count bindings witness.
  pose proof(SourceSignedContext.coverage C M H env cval ctx foundation)as cover.
  destruct(SourceCanonicalNodeGroup.selected C M H env ctx cval own presentations cover _ t run)as[selected[recorded group]].
  exact(SourceNodeAdmission.checked C M H TupleExt env model phi mode ctx own presentations cover
    (SourceSignedContext.signatures C M H env cval ctx foundation)(SourceSignedContext.syntax C M H env cval ctx foundation)
    (SourceSignedContext.readings C M H env cval ctx foundation)infer_calls defeq_calls eager_calls root base xs fuel t rho
    run depth count bindings(SourceSignedContext.widths C M H env cval ctx foundation _ recorded)witness).
Qed.
End Admission.
End SourceSignedNodeAdmission.
Print Assumptions SourceSignedNodeAdmission.checked.
