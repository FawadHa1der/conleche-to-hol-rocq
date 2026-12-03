(** Full NWFAt preservation for the actual concrete miss branch.
    The rank extension is the one in pinned WFProofs.lean wf_push_scr /
    wf_push_pers: preserve old live ranks and assign the old relevant count
    to every previously absent handle. No correctness property of the
    interner, lookup, metadata or rank extension is postulated. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNameWF AguaLArenaTypedNameInternTables
 AguaLArenaTypedNameInternAppend.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNameWF AguaLArenaTypedNameInternTables
 AguaLArenaTypedNameInternAppend.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedNameInternWF.

Definition nAppendBound (st:NStore) : nat :=
 if nScratchOn st then nNodeCount st else nTableCount(nPers st).
Definition nAppendRank (st:NStore) (rank:handle NameKind->nat) (h:handle NameKind) : nat :=
 match nStoreView st h with Some _=>rank h | None=>nAppendBound st end.

Lemma n_append_rank_old st rank h : NLive st h -> nAppendRank st rank h=rank h.
Proof. intros[v View];unfold nAppendRank;rewrite View;reflexivity. Qed.
Lemma n_append_rank_new st rank w : nStoreCapOK st w ->
 nAppendRank st rank(nStoreFresh st w)=nAppendBound st.
Proof. intro Cap;unfold nAppendRank;rewrite(n_store_fresh_absent st w Cap);reflexivity. Qed.
Lemma n_live_closed_persistent st h : nScratchOn st=false -> NLive st h -> persistent h=true.
Proof.
 intros Off[v View];unfold nStoreView in View;destruct(persistent h)eqn:Pers;[reflexivity|].
 rewrite Off in View;discriminate.
Qed.
Lemma n_wf_rank_append_bound hashes st rank h : NWFAt hashes st rank -> NLive st h ->
 (rank h<nAppendBound st)%nat.
Proof.
 intros WF Live;unfold nAppendBound;destruct(nScratchOn st)eqn:On.
 - exact(n_rank_below_node_count st rank h(n_wf_rank hashes st rank WF)Live).
 - exact(n_wf_rank_p hashes st rank WF h(n_live_closed_persistent st h On Live)Live).
Qed.

Theorem n_append_wf_at hashes st rank w :
 NWFAt hashes st rank -> NViewOK st w -> nStoreCapOK st w ->
 nTableFind(nPers st)w=None -> nTableFind(nScr st)w=None ->
 NWFAt hashes(nStoreAppend hashes st w)(nAppendRank st rank).
Proof.
 intros WF Valid Cap MissP MissS.
 set(after:=nStoreAppend hashes st w).
 set(fresh:=nStoreFresh st w).
 assert(NewView:nStoreView after fresh=Some w)by(apply n_append_new_view;exact Cap).
 assert(NewPers:persistent fresh=negb(nScratchOn st))by(apply n_store_fresh_persistent;exact Cap).
 assert(NewRank:nAppendRank st rank fresh=nAppendBound st)by(apply n_append_rank_new;exact Cap).
 assert(Mono:forall h v,nStoreView st h=Some v -> nStoreView after h=Some v).
 { intros h v View;apply n_append_view_mono;exact View. }
 assert(LiveMono:forall h,NLive st h -> NLive after h).
 { intros h[v View];exists v;apply Mono;exact View. }
 assert(Inv:forall h v,nStoreView after h=Some v ->
  nStoreView st h=Some v \/ (h=fresh /\ v=w)).
 { intros h v View;apply(n_append_view_inv hashes st w h v);[exact Cap|exact View]. }
 assert(DerOld:forall h,NLive st h -> nStoreDerived after h=nStoreDerived st h).
 { intros h Live;apply n_append_derived_old;
   [exact(n_wf_sized_p hashes st rank WF)|exact(n_wf_sized_s hashes st rank WF)|exact Live]. }
 assert(DerView:forall v,NViewOK st v ->
  nStoreDerOfView hashes after v=nStoreDerOfView hashes st v).
 { intros v V;apply n_append_der_of_view;
   [exact(n_wf_sized_p hashes st rank WF)|exact(n_wf_sized_s hashes st rank WF)|exact V]. }
 assert(FindP:forall v,nTableFind(nPers after)v=
  if nScratchOn st then nTableFind(nPers st)v else
  if nViewEq v w then Some fresh else nTableFind(nPers st)v).
 { intro v;apply n_append_find_p. }
 assert(FindS:forall v,nTableFind(nScr after)v=
  if nScratchOn st then
   if nViewEq v w then Some fresh else nTableFind(nScr st)v
  else nTableFind(nScr st)v).
 { intro v;apply n_append_find_s. }
 assert(Count:nNodeCount after=Datatypes.S(nNodeCount st))by(apply n_append_count).
 assert(PCount:nTableCount(nPers after)=
  if nScratchOn st then nTableCount(nPers st)else Datatypes.S(nTableCount(nPers st)))
  by(apply n_append_pers_count).
 constructor.
 - intros h v View c Child;destruct(Inv h v View)as[Old|[Same SameV]].
   + destruct(n_wf_children hashes st rank WF h v Old c Child)as[Live[Less Lifetime]].
     split;[apply LiveMono;exact Live|split;[|exact Lifetime]].
     rewrite(n_append_rank_old st rank c Live),
      (n_append_rank_old st rank h(ex_intro _ v Old));exact Less.
   + subst h v;pose proof(Valid c Child)as Live.
     split;[apply LiveMono;exact Live|split].
     * rewrite(n_append_rank_old st rank c Live),NewRank.
       exact(n_wf_rank_append_bound hashes st rank c WF Live).
     * intro Pers;rewrite NewPers in Pers;destruct(nScratchOn st)eqn:On;[discriminate|].
       exact(n_live_closed_persistent st c On Live).
 - intros h Pers[v View];destruct(Inv h v View)as[Old|[Same SameV]].
   + rewrite(n_append_rank_old st rank h(ex_intro _ v Old)),PCount.
     pose proof(n_wf_rank_p hashes st rank WF h Pers(ex_intro _ v Old))as Less.
     destruct(nScratchOn st);lia.
   + subst h;rewrite NewRank,PCount;unfold nAppendBound.
     rewrite NewPers in Pers;destruct(nScratchOn st);[discriminate|lia].
 - intros h Scr[v View];destruct(Inv h v View)as[Old|[Same SameV]].
   + rewrite(n_append_rank_old st rank h(ex_intro _ v Old)),Count.
     pose proof(n_wf_rank_s hashes st rank WF h Scr(ex_intro _ v Old));lia.
   + subst h;rewrite NewRank,Count;unfold nAppendBound,nNodeCount;
     destruct(nScratchOn st);lia.
 - intros v h;rewrite FindP;destruct(nScratchOn st)eqn:On.
   + split.
     * intro Hit;destruct(proj1(n_wf_cons_p hashes st rank WF v h)Hit)as[View Pers].
       split;[apply Mono;exact View|exact Pers].
     * intros[View Pers];destruct(Inv h v View)as[Old|[Same SameV]].
       -- apply(proj2(n_wf_cons_p hashes st rank WF v h));split;assumption.
       -- subst h;rewrite NewPers in Pers;rewrite ?On in Pers;discriminate.
   + split.
     * destruct(nViewEq v w)eqn:Eq;intro Hit.
       -- apply n_view_eq_law in Eq;subst v;injection Hit as Same;subst h.
          split;[exact NewView|rewrite NewPers;rewrite ?On;reflexivity].
       -- destruct(proj1(n_wf_cons_p hashes st rank WF v h)Hit)as[View Pers].
          split;[apply Mono;exact View|exact Pers].
     * intros[View Pers];destruct(Inv h v View)as[Old|[Same SameV]].
       -- pose proof(proj2(n_wf_cons_p hashes st rank WF v h)(conj Old Pers))as Hit.
          destruct(nViewEq v w)eqn:Eq;[|exact Hit].
          apply n_view_eq_law in Eq;subst v;rewrite MissP in Hit;discriminate.
       -- subst h v;rewrite n_view_eq_refl;reflexivity.
 - intros v h;rewrite FindS;destruct(nScratchOn st)eqn:On.
   + split.
     * destruct(nViewEq v w)eqn:Eq;intro Hit.
       -- apply n_view_eq_law in Eq;subst v;injection Hit as Same;subst h.
          split;[exact NewView|rewrite NewPers;rewrite ?On;reflexivity].
       -- destruct(proj1(n_wf_cons_s hashes st rank WF v h)Hit)as[View Scr].
          split;[apply Mono;exact View|exact Scr].
     * intros[View Scr];destruct(Inv h v View)as[Old|[Same SameV]].
       -- pose proof(proj2(n_wf_cons_s hashes st rank WF v h)(conj Old Scr))as Hit.
          destruct(nViewEq v w)eqn:Eq;[|exact Hit].
          apply n_view_eq_law in Eq;subst v;rewrite MissS in Hit;discriminate.
       -- subst h v;rewrite n_view_eq_refl;reflexivity.
   + split.
     * intro Hit;destruct(proj1(n_wf_cons_s hashes st rank WF v h)Hit)as[View Scr].
       split;[apply Mono;exact View|exact Scr].
     * intros[View Scr];destruct(Inv h v View)as[Old|[Same SameV]].
       -- apply(proj2(n_wf_cons_s hashes st rank WF v h));split;assumption.
       -- subst h;rewrite NewPers in Scr;rewrite ?On in Scr;discriminate.
 - intros v h;rewrite FindS,FindP;destruct(nScratchOn st)eqn:On.
   + destruct(nViewEq v w)eqn:Eq;intro Hit.
     * apply n_view_eq_law in Eq;subst v;exact MissP.
     * exact(n_wf_fresh hashes st rank WF v h Hit).
   + intro Hit;rewrite(n_wf_scratch_off hashes st rank WF On),n_table_find_empty in Hit;discriminate.
 - intros h v View;destruct(Inv h v View)as[Old|[Same SameV]].
   + assert(V:NViewOK st v).
     { intros c Child;exact(proj1(n_wf_children hashes st rank WF h v Old c Child)). }
     rewrite(DerOld h(ex_intro _ v Old)),(DerView v V).
     exact(n_wf_der_exact hashes st rank WF h v Old).
   + subst h v;rewrite(DerView w Valid);apply n_append_derived_new;
     [exact(n_wf_sized_p hashes st rank WF)|exact(n_wf_sized_s hashes st rank WF)|exact Cap].
 - exact(proj1(n_append_sized hashes st w(n_wf_sized_p hashes st rank WF)(n_wf_sized_s hashes st rank WF))).
 - exact(proj2(n_append_sized hashes st w(n_wf_sized_p hashes st rank WF)(n_wf_sized_s hashes st rank WF))).
 - exact(proj1(n_append_cap hashes st w(n_wf_cap_p hashes st rank WF)(n_wf_cap_s hashes st rank WF)Cap)).
 - exact(proj2(n_append_cap hashes st w(n_wf_cap_p hashes st rank WF)(n_wf_cap_s hashes st rank WF)Cap)).
 - intro Off;change(nScratchOn st=false)in Off.
   unfold after;cbn[nStoreAppend nScr];rewrite Off;exact(n_wf_scratch_off hashes st rank WF Off).
Qed.

(** The public find misses exactly in the source situations needed by the
    append proof. The closed scratch table is obtained from full NWFAt. *)
Theorem n_wf_find_miss_tables hashes st rank w :
 NWFAt hashes st rank -> nStoreFind st w=None ->
 nTableFind(nPers st)w=None /\ nTableFind(nScr st)w=None.
Proof.
 intros WF Miss;unfold nStoreFind in Miss.
 destruct(nTableFind(nPers st)w)eqn:Pers;[discriminate|split;[reflexivity|]].
 destruct(nScratchOn st)eqn:On;[exact Miss|].
 rewrite(n_wf_scratch_off hashes st rank WF On);apply n_table_find_empty.
Qed.
Theorem n_append_wf_miss hashes st rank w :
 NWFAt hashes st rank -> NViewOK st w -> nStoreCapOK st w -> nStoreFind st w=None ->
 NWFAt hashes(nStoreAppend hashes st w)(nAppendRank st rank).
Proof.
 intros WF Valid Cap Miss;destruct(n_wf_find_miss_tables hashes st rank w WF Miss)as[P S].
 exact(n_append_wf_at hashes st rank w WF Valid Cap P S).
Qed.

End AguaLArenaTypedNameInternWF.
Print Assumptions AguaLArenaTypedNameInternWF.n_append_wf_at.
Print Assumptions AguaLArenaTypedNameInternWF.n_append_wf_miss.
