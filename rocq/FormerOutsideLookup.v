(** Temporary former installation changes only the current block's own
    names. External class targets therefore refer to the previous stored
    foundation, even before the new block has a complete presentation. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall BlockPositivity FormerCheckFacts FormerLookupFacts.
Unset Implicit Arguments.
Module FormerOutsideLookup.
Import BlockInstallation BlockPositivity.
Theorem checked:forall ops env raw isRec next cvs p ctx holes,
  checkBlockInds ops env raw isRec=ret(next,(cvs,p))->
  blockNestCtx p cvs(Env_find next)=ret(ctx,holes)->forall n,
  Name_mem n(ctxNames ctx)=false->Env_find next n=Env_find env n.
Proof.
  intros ops env raw isRec next cvs p ctx holes run context n outside.
  pose proof(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ run context)as names.
  destruct(FormerCheckFacts.checkBlockInds_runs _ _ _ _ _ _ _ run)
    as[ms[members[cv[s[qs[_[_[_[_[_[_ installed]]]]]]]]]]].
  rewrite installed;apply FormerLookupFacts.other;rewrite names.
  intro present;apply FormerCheckFacts.name_mem_true in present;rewrite present in outside;discriminate.
Qed.
End FormerOutsideLookup.
Print Assumptions FormerOutsideLookup.checked.
