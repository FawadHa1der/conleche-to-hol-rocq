(** Capability provenance enriches the audited signed foundation without
    changing its models, recorded data, or existing semantic interfaces. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  SourceSignedFoundation SourceStoredFoundation SourceFoundation SourceModelExtension StoredCapabilitySyntax.
Unset Implicit Arguments.
Module SourceCapableFoundation.
Section State.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Record State(env:Env)(model:EnvModel env):Type:={
  signed:SourceSignedFoundation.State C M H env model;
  capabilities:StoredCapabilitySyntax.Coverage env
    (SourceStoredFoundation.blocks C M H env model(SourceSignedFoundation.stored C M H env model signed))
}.
Definition empty:State Env_empty(@EnvModel_empty V ST).
Proof.
  refine({|signed:=SourceSignedFoundation.empty C M H|});apply StoredCapabilitySyntax.empty.
Defined.
Definition ordinary:forall env(model:EnvModel env)next(nextModel:EnvModel next),
  State env model->SourceFoundation.Holds C M H next nextModel->
  SourceModelExtension.Holds env(em_cval model)next(em_cval nextModel)->
  (forall n cv caps,Env_find next n=Some(CIInd cv caps)->Env_find env n=Some(CIInd cv caps))->
  State next nextModel.
Proof.
  intros env model next nextModel old foundation growth back.
  refine({|signed:=SourceSignedFoundation.ordinary C M H env model next nextModel
    (signed env model old)foundation growth back|}).
  change(StoredCapabilitySyntax.Coverage next
    (SourceStoredFoundation.blocks C M H env model(SourceSignedFoundation.stored C M H env model(signed env model old)))).
  exact(StoredCapabilitySyntax.coverage_extension env next(SourceModelExtension.lookup _ _ _ _ growth)_
    (capabilities env model old)).
Defined.
End State.
End SourceCapableFoundation.
Print Assumptions SourceCapableFoundation.ordinary.
