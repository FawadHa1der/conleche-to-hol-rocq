(** Source-only persistent push preserves exactly the eleven promotion
    clauses. A matching scratch entry is permitted. The rank update reads
    the original store, retaining live scratch ranks; the new persistent
    node receives the old persistent count. No off-image WF is used. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternTables AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNamePromotionWF AguaLArenaTypedNamePersistentOps.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternTables AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNamePromotionWF AguaLArenaTypedNamePersistentOps.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedNamePersistentWF.

Theorem n_persistent_append_wf_at hashes st rank v:
 NPromotionWFAt hashes st rank->NViewOK st v->NViewPersistent v->
 nPersistentCapOK st v->nTableFind(nPers st)v=None->
 NPromotionWFAt hashes(nPersistentAppend hashes st v)(nPersistentAppendRank st rank).
Proof.
 intros WF Valid Persistent Cap Miss.
 set(after:=nPersistentAppend hashes st v).
 set(fresh:=nPersistentFresh st v).
 assert(NewView:nStoreView after fresh=Some v)by(apply n_persistent_append_new_view;exact Cap).
 assert(NewPers:persistent fresh=true)by(apply n_persistent_fresh_persistent;exact Cap).
 assert(NewRank:nPersistentAppendRank st rank fresh=nTableCount(nPers st))
  by(apply n_persistent_rank_new;exact Cap).
 assert(Mono:forall h out,nStoreView st h=Some out->nStoreView after h=Some out).
 { intros h out View;apply n_persistent_append_view_mono;exact View. }
 assert(LiveMono:forall h,NLive st h->NLive after h).
 { intros h[out View];exists out;apply Mono;exact View. }
 assert(Inv:forall h out,nStoreView after h=Some out->
  nStoreView st h=Some out \/ (h=fresh /\ out=v)).
 { intros h out View;eapply n_persistent_append_view_inv;[exact Cap|exact View]. }
 assert(DerOld:forall h,NLive st h->nStoreDerived after h=nStoreDerived st h).
 { intros h Live;apply n_persistent_append_derived_old;
   [exact(n_promotion_sized_p hashes st rank WF)|exact Live]. }
 assert(DerView:forall out,NViewOK st out->nStoreDerOfView hashes after out=nStoreDerOfView hashes st out).
 { intros out Good;apply n_persistent_append_der_of_view;
   [exact(n_promotion_sized_p hashes st rank WF)|exact Good]. }
 assert(FindP:forall out,nTableFind(nPers after)out=
  if nViewEq out v then Some fresh else nTableFind(nPers st)out).
 { intro out;apply n_persistent_append_find. }
 assert(PCount:nTableCount(nPers after)=Datatypes.S(nTableCount(nPers st)))
  by(apply n_persistent_append_count).
 assert(Count:nNodeCount after=Datatypes.S(nNodeCount st))by(apply n_persistent_append_node_count).
 constructor.
 - intros h out View c Child;destruct(Inv h out View)as[Old|[Same SameV]].
   + destruct(n_promotion_children hashes st rank WF h out Old c Child)as[Live[Less Lifetime]].
     split;[apply LiveMono;exact Live|split;[|exact Lifetime]].
     rewrite(n_persistent_rank_old st rank c Live),
      (n_persistent_rank_old st rank h(ex_intro _ out Old));exact Less.
   + subst h out;pose proof(Valid c Child)as Live.
     split;[apply LiveMono;exact Live|split].
     * rewrite(n_persistent_rank_old st rank c Live),NewRank.
       exact(n_promotion_rank_p hashes st rank WF c(Persistent c Child)Live).
     * intros _;exact(Persistent c Child).
 - intros h Pers[out View];destruct(Inv h out View)as[Old|[Same SameV]].
   + rewrite(n_persistent_rank_old st rank h(ex_intro _ out Old)),PCount.
     pose proof(n_promotion_rank_p hashes st rank WF h Pers(ex_intro _ out Old));lia.
   + subst h;rewrite NewRank,PCount;lia.
 - intros h Scr[out View];destruct(Inv h out View)as[Old|[Same SameV]].
   + rewrite(n_persistent_rank_old st rank h(ex_intro _ out Old)),Count.
     pose proof(n_promotion_rank_s hashes st rank WF h Scr(ex_intro _ out Old));lia.
   + subst h;rewrite NewPers in Scr;discriminate.
 - intros out h;rewrite FindP;split.
   + destruct(nViewEq out v)eqn:Eq;intro Hit.
     * apply n_view_eq_law in Eq;subst out;injection Hit as Same;subst h.
       split;[exact NewView|exact NewPers].
     * destruct(proj1(n_promotion_cons_p hashes st rank WF out h)Hit)as[View Pers].
       split;[apply Mono;exact View|exact Pers].
   + intros[View Pers];destruct(Inv h out View)as[Old|[Same SameV]].
     * pose proof(proj2(n_promotion_cons_p hashes st rank WF out h)(conj Old Pers))as Hit.
       destruct(nViewEq out v)eqn:Eq;[|exact Hit].
       apply n_view_eq_law in Eq;subst out;rewrite Miss in Hit;discriminate.
     * subst h out;rewrite n_view_eq_refl;reflexivity.
 - intros out h;change(nTableFind(nScr st)out=Some h <->nStoreView after h=Some out /\ persistent h=false).
   split.
   + intro Hit;destruct(proj1(n_promotion_cons_s hashes st rank WF out h)Hit)as[View Scr].
     split;[apply Mono;exact View|exact Scr].
   + intros[View Scr];destruct(Inv h out View)as[Old|[Same SameV]].
     * apply(proj2(n_promotion_cons_s hashes st rank WF out h));split;assumption.
     * subst h;rewrite NewPers in Scr;discriminate.
 - intros h out View;destruct(Inv h out View)as[Old|[Same SameV]].
   + assert(OutValid:NViewOK st out).
     { intros c Child;exact(proj1(n_promotion_children hashes st rank WF h out Old c Child)). }
     rewrite(DerOld h(ex_intro _ out Old)),(DerView out OutValid).
     exact(n_promotion_der_exact hashes st rank WF h out Old).
   + subst h out;rewrite(DerView v Valid);apply n_persistent_append_derived_new;
     [exact(n_promotion_sized_p hashes st rank WF)|exact Cap].
 - apply n_persistent_append_sized;exact(n_promotion_sized_p hashes st rank WF).
 - exact(n_promotion_sized_s hashes st rank WF).
 - apply n_persistent_append_cap;[exact(n_promotion_cap_p hashes st rank WF)|exact Cap].
 - exact(n_promotion_cap_s hashes st rank WF).
 - exact(n_promotion_scratch_off hashes st rank WF).
Qed.

(** Capacity is used only after an actual checked persistent miss. A hit
    derives its persistent view from consP; no arbitrary map entry is trusted. *)
Theorem n_persistent_checked_spec hashes st rank v h after:
 NPromotionWFAt hashes st rank->NViewOK st v->NViewPersistent v->
 nPersistentInternChecked hashes st v=Some(h,after)->
 NPromotionWFAt hashes after(nPersistentInternRank st rank v) /\
 persistent h=true /\ nStoreView after h=Some v /\
 nStoreDerived after h=nStoreDerOfView hashes st v /\
 nScr after=nScr st /\ nScratchOn after=nScratchOn st /\
 (forall i out,nStoreView st i=Some out->nStoreView after i=Some out) /\
 (forall i,NLive st i->nStoreDerived after i=nStoreDerived st i).
Proof.
 intros WF Valid Persistent Result.
 unfold nPersistentInternChecked in Result;unfold nPersistentInternRank.
 destruct(nTableFind(nPers st)v)as[found|]eqn:Find.
 - injection Result as Handle Store;subst h after.
   destruct(proj1(n_promotion_cons_p hashes st rank WF v found)Find)as[View Pers].
   split;[exact WF|split;[exact Pers|split;[exact View|split]]].
   + exact(n_promotion_der_exact hashes st rank WF found v View).
   + split;[reflexivity|split;[reflexivity|split]].
     * intros i out Old;exact Old.
     * intros i Live;reflexivity.
 - destruct(Z.of_nat(nTableSizeOf(nPers st)v)<?nameIndexCap)eqn:Room;[|discriminate].
   apply Z.ltb_lt in Room;change(nPersistentCapOK st v)in Room.
   injection Result as Handle Store;subst h after.
   split;[exact(n_persistent_append_wf_at hashes st rank v WF Valid Persistent Room Find)|].
   split;[exact(n_persistent_fresh_persistent st v Room)|].
   split;[exact(n_persistent_append_new_view hashes st v Room)|].
   split;[exact(n_persistent_append_derived_new hashes st v(n_promotion_sized_p hashes st rank WF)Room)|].
   split;[reflexivity|split;[reflexivity|split]].
   + intros i out View;apply n_persistent_append_view_mono;exact View.
   + intros i Live;apply n_persistent_append_derived_old;[exact(n_promotion_sized_p hashes st rank WF)|exact Live].
Qed.

End AguaLArenaTypedNamePersistentWF.
Print Assumptions AguaLArenaTypedNamePersistentWF.n_persistent_append_wf_at.
Print Assumptions AguaLArenaTypedNamePersistentWF.n_persistent_checked_spec.
