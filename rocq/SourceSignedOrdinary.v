(** Actual nondata insertion retains all recorded typed signatures. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  SourceFoundation SourceSignedFoundation SourceModelExtension SourceOrdinaryShape.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSignedOrdinary.
Section Insertion.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Definition cons:forall env(model:EnvModel env)ci(nextModel:EnvModel(mkEnv(ci::env_consts env)(env_tables env))),
  SourceSignedFoundation.State C M H env model->
  SourceFoundation.Holds C M H(mkEnv(ci::env_consts env)(env_tables env))nextModel->
  SourceModelExtension.Holds env(em_cval model)(mkEnv(ci::env_consts env)(env_tables env))(em_cval nextModel)->
  SourceOrdinaryShape.dataInfo ci=false->
  SourceSignedFoundation.State C M H(mkEnv(ci::env_consts env)(env_tables env))nextModel.
Proof.
  intros env model ci nextModel old foundation growth ordinary.
  apply(SourceSignedFoundation.ordinary C M H env model _ nextModel old foundation growth).
  intros n cv caps lookup;destruct(Env_find_prepend_inv env ci(CIInd cv caps)n lookup)as[[name equal]|[name prior]];
    [subst ci;discriminate|exact prior].
Defined.
End Insertion.
End SourceSignedOrdinary.
Print Assumptions SourceSignedOrdinary.cons.
