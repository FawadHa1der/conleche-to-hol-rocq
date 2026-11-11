(** Complete source admission supplies the persistent foundation's
    fitted-parameter and all-component index agreement theorem. The
    ownership and G clauses remain in the accepted input predicate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockInstall BlockPositivity CoreReduction CoreKnot SourceClaims StoredLfpDatum StoredContainerCoverage
  StoredPresentationVisibility SourceSignedContext SourcePosTree SourceNodeRuns SourceNodeList
  SourceCanonicalNodeGroup SourceNodeBindingMotive SourceNodeAdmission SourceNodeOwners SourceNodeCoordinates SourceNodeAdmissible SourceNodeAdmissionProjection SourceSignedNodeAdmission.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSignedAdmittedNode.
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
Theorem checked:forall root base xs fuel ns par b G rho,
  let t:=SourceNodeOwners.entry ns b in
  let datum:=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t))in
  let psi:=UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))in
  0<b->SourceNodeRuns.Runs(opsAt mode fuel)env ctx t->length root=hiAt ctx 0->ctxNumParams ctx<=length xs->
  SourceNodeBindingMotive.Node ctx root t->
  SourceNodeAdmissible.Adm C M H cval env ctx own blocks ns phi base xs root par b G rho->
  StoredLfpDatum.ParameterSat C M H datum psi rho /\forall c,c<StoredLfpDatum.width datum->
    StoredLfpDatum.indices C M H datum psi rho c=
      StoredLfpDatum.indices C M H datum psi(SourceNodeList.nodeFrame C M H cval env ctx phi base xs t)c.
Proof.
  intros root base xs fuel ns par b G rho t datum psi positive run depth count bindings admitted.
  apply(SourceSignedNodeAdmission.checked C M H TupleExt env model phi mode ctx own foundation
    infer_calls defeq_calls eager_calls root base xs fuel t rho run depth count bindings).
  exact(SourceNodeAdmissionProjection.witness C M H env model ctx own blocks ns phi base xs root par b G rho positive admitted).

Qed.
End Admission.
End SourceSignedAdmittedNode.
Print Assumptions SourceSignedAdmittedNode.checked.
