(** Actual nondata insertion preserves the enriched persistent state. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  SourceFoundation SourceCapableFoundation SourceModelExtension SourceOrdinaryShape.
Unset Implicit Arguments.
Module SourceCapableOrdinary.
Section Insertion.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Definition cons:forall env(model:EnvModel env)ci(nextModel:EnvModel(mkEnv(ci::env_consts env)(env_tables env))),
  SourceCapableFoundation.State C M H env model->
  SourceFoundation.Holds C M H(mkEnv(ci::env_consts env)(env_tables env))nextModel->
  SourceModelExtension.Holds env(em_cval model)(mkEnv(ci::env_consts env)(env_tables env))(em_cval nextModel)->
  SourceOrdinaryShape.dataInfo ci=false->
  SourceCapableFoundation.State C M H(mkEnv(ci::env_consts env)(env_tables env))nextModel.
Proof.
  intros env model ci nextModel old foundation growth ordinary.
  apply(SourceCapableFoundation.ordinary C M H env model _ nextModel old foundation growth).
  intros n cv caps lookup;destruct(Env_find_prepend_inv env ci(CIInd cv caps)n lookup)as[[name equal]|[name prior]];
    [subst ci;discriminate|exact prior].
Defined.
End Insertion.
End SourceCapableOrdinary.
Print Assumptions SourceCapableOrdinary.cons.
