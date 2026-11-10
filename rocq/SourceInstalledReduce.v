(** Opaque identities persist under semantic extensions that can install
    projection tables, beyond the constant-only EnvironmentGrowth relation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall ResolvedReading
  SourceModelExtension SourceTrustStage SourceReduceInvariant SourceOfReduceModel.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstalledReduce.
Module T:=SourceTrustStage.
Definition AxiomsBack env next:=forall c cv,Env_find next c=Some(CIAxiom cv)->Env_find env c=Some(CIAxiom cv).
Lemma stored_back:forall env next,AxiomsBack env next->forall c,
  T.reduceStoredOk next c=true->T.reduceStoredOk env c=true.
Proof.
  intros env next back c h;unfold T.reduceStoredOk in *;destruct(Env_find next c)as[ci|]eqn:hf;[destruct ci|];try discriminate.
  rewrite(back _ _ hf);exact h.
Qed.
Section Model.
Context{V:Type}{ST:SetTheory V}.
Theorem conservative:forall env(model:EnvModel env)next(nextModel:EnvModel next),
  SourceModelExtension.Holds env(em_cval model)next(em_cval nextModel)->
  SourceReduceInvariant.Certified env model->
  (forall c,Name_mem c T.reduceOpNames=true->T.reduceStoredOk next c=true->T.reduceStoredOk env c=true)->
  SourceReduceInvariant.Certified next nextModel.
Proof.
  intros env model next nextModel he old back c hn hs.
  pose proof(back c hn hs)as hold;destruct(old c hn hold)as[ht hi].
  pose proof(SourceModelExtension.lookup _ _ _ _ he)as hl.
  pose proof(SourceModelExtension.values _ _ _ _ he)as hv.
  split;[exact(ResolvedReading.constsResolve_extend env next hl _ ht)|].
  intros phi rho a ha.
  rewrite(ResolvedReading.interp_resolved(em_cval model)(em_cval nextModel)env next hl hv _ ht)in ha.
  rewrite(ResolvedReading.interp_resolved(em_cval model)(em_cval nextModel)env next hl hv _
    (SourceReduceInvariant.stored_resolved env c hold)).
  exact(hi phi rho a ha).
Qed.
Theorem data:forall env(model:EnvModel env)next(nextModel:EnvModel next),
  SourceModelExtension.Holds env(em_cval model)next(em_cval nextModel)->AxiomsBack env next->
  SourceReduceInvariant.Certified env model->SourceReduceInvariant.Certified next nextModel.
Proof.
  intros env model next nextModel he back old;apply(conservative env model next nextModel he old).
  intros c hn hs;exact(stored_back env next back c hs).
Qed.
End Model.
End SourceInstalledReduce.
Print Assumptions SourceInstalledReduce.data.
