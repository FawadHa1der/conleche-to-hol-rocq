(** Previously recorded containers retain complete ordered metadata in
    the temporary former environment. Only external names are covered:
    the block currently being constructed has no stored clause yet. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity StoredLfpDatum
  StoredContainerCoverage StoredContainerGrowth StoredCoverageTransport.
Unset Implicit Arguments.
Module StoredFormerContext.
Import BlockInstallation BlockPositivity.
Theorem cover:forall V env next ctx(blocks:list(StoredLfpDatum.Data V)),
  (forall n ci,Env_find env n=Some ci->Env_find next n=Some ci)->
  StoredContainerGrowth.ConstructorNames env->
  StoredCoverageTransport.AllFamilies env blocks->StoredCoverageTransport.Metadata env blocks->
  (forall n,ctxFind ctx n=Env_find next n)->
  (forall n,Name_mem n(ctxNames ctx)=false->Env_find next n=Env_find env n)->
  StoredContainerCoverage.Cover next ctx blocks.
Proof.
  intros V env next ctx blocks growth names families metadata find outside;constructor.
  - exact find.
  - intros n cv caps found external nonquot.
    rewrite(outside n external)in found;exact(families n cv caps found nonquot).
  - intros datum recorded.
    exact(StoredContainerGrowth.block env next(StoredCoverageTransport.context env)ctx
      growth(fun _=>eq_refl)find names V datum
      (metadata(StoredCoverageTransport.context env)(fun _=>eq_refl)datum recorded)).
Qed.
End StoredFormerContext.
Print Assumptions StoredFormerContext.cover.
