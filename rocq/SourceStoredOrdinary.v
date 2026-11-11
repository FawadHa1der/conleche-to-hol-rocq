(** Stored LFP coverage survives a semantic extension that adds no
    inductive former. The actual ordinary constant shape supplies that
    reflection; arbitrary existing data and tables are allowed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  BlockInstall BlockPositivity SourceModelExtension SourceFoundation SourceOrdinaryShape
  StoredContainerGrowth StoredCoverageTransport StoredPresentationVisibility SourceStoredFoundation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceStoredOrdinary.
Import BlockInstallation BlockPositivity.
Module S:=SourceStoredFoundation.
Module T:=StoredCoverageTransport.
Module PV:=StoredPresentationVisibility.
Section Ordinary.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Definition preserve:forall env(model:EnvModel env)next(nextModel:EnvModel next),
  S.State C M H env model->SourceFoundation.Holds C M H next nextModel->
  SourceModelExtension.Holds env(em_cval model)next(em_cval nextModel)->
  (forall n cv caps,Env_find next n=Some(CIInd cv caps)->Env_find env n=Some(CIInd cv caps))->
  S.State C M H next nextModel.
Proof.
  intros env model next nextModel old foundation extension back.
  set(nextStored:=PV.transport C M H env next(em_cval model)(em_cval nextModel)extension(S.stored C M H env model old)).
  refine({|S.foundation:=foundation;S.stored:=nextStored|}).
  - intros n cv caps hf;apply Forall_forall;intros ctor hc.
    destruct(proj1(Forall_forall _ _)(S.constructor_names C M H env model old n cv caps(back n cv caps hf))ctor hc)as[ci hi].
    exists ci;exact(SourceModelExtension.lookup _ _ _ _ extension ctor ci hi).
  - change(T.AllFamilies next(S.blocks C M H env model old)).
    intros n cv caps hf nq;exact(S.families C M H env model old n cv caps(back n cv caps hf)nq).
  - change(T.Metadata next(S.blocks C M H env model old)).
    intros ctx find datum hd.
    exact(StoredContainerGrowth.block env next(T.context env)ctx
      (SourceModelExtension.lookup _ _ _ _ extension)(fun _=>eq_refl)find
      (S.constructor_names C M H env model old)V datum
      (S.metadata C M H env model old(T.context env)(fun _=>eq_refl)datum hd)).
  - exact(S.widths C M H env model old).
  - exact(S.level_syntax C M H env model old).
Defined.
Definition cons:forall env(model:EnvModel env)ci(nextModel:EnvModel(mkEnv(ci::env_consts env)(env_tables env))),
  S.State C M H env model->SourceFoundation.Holds C M H (mkEnv(ci::env_consts env)(env_tables env)) nextModel->
  SourceModelExtension.Holds env(em_cval model)(mkEnv(ci::env_consts env)(env_tables env))(em_cval nextModel)->SourceOrdinaryShape.dataInfo ci=false->
  S.State C M H (mkEnv(ci::env_consts env)(env_tables env)) nextModel.
Proof.
  intros env model ci nextModel old foundation extension ordinary.
  apply(preserve env model _ nextModel old foundation extension).
  intros n cv caps hf;destruct(Env_find_prepend_inv env ci(CIInd cv caps)n hf)as[[hn hc]|[hn hold]];[|exact hold].
  subst ci;discriminate.
Defined.
End Ordinary.
End SourceStoredOrdinary.
Print Assumptions SourceStoredOrdinary.cons.
