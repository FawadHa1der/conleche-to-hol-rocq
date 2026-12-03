(** All fifteen LWFAt fields are preserved for the actual concrete miss
    branch, with the same hash primitives and full nested NStoreWF.
    The rank extension is the one in pinned WFProofs.lean wf_push_scr /
    wf_push_pers: preserve old live ranks and assign the old relevant count
    to every previously absent handle. No correctness property of the
    interner, lookup, metadata or rank extension is postulated. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedLevelDenotation AguaLArenaTypedLevelRank
 AguaLArenaTypedLevelOperations AguaLArenaTypedLevelWF AguaLArenaTypedLevelInternTables
 AguaLArenaTypedLevelInternAppend AguaLArenaTypedNameOperations
 AguaLArenaTypedNameRank AguaLArenaTypedNameWF AguaLArenaTypedNameInternWF.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedLevelDenotation AguaLArenaTypedLevelRank
 AguaLArenaTypedLevelOperations AguaLArenaTypedLevelWF AguaLArenaTypedLevelInternTables
 AguaLArenaTypedLevelInternAppend AguaLArenaTypedNameOperations
 AguaLArenaTypedNameRank AguaLArenaTypedNameWF AguaLArenaTypedNameInternWF.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedLevelInternWF.

Definition lAppendBound (st:LStore) : nat :=
 if lScratchOn st then lNodeCount st else lTableCount(lPers st).
Definition lAppendRank (st:LStore) (rank:handle LevelKind->nat) (h:handle LevelKind) : nat :=
 match lStoreView st h with Some _=>rank h | None=>lAppendBound st end.

Lemma l_append_rank_old st rank h : LLive st h -> lAppendRank st rank h=rank h.
Proof. intros[v View];unfold lAppendRank;rewrite View;reflexivity. Qed.
Lemma l_append_rank_new st rank w : lStoreCapOK st w ->
 lAppendRank st rank(lStoreFresh st w)=lAppendBound st.
Proof. intro Cap;unfold lAppendRank;rewrite(l_store_fresh_absent st w Cap);reflexivity. Qed.
Lemma l_live_closed_persistent st h : lScratchOn st=false -> LLive st h -> persistent h=true.
Proof.
 intros Off[v View];unfold lStoreView in View;destruct(persistent h)eqn:Pers;[reflexivity|].
 rewrite Off in View;discriminate.
Qed.
Lemma l_wf_rank_append_bound hashes st rank h : LWFAt hashes st rank -> LLive st h ->
 (rank h<lAppendBound st)%nat.
Proof.
 intros WF Live;unfold lAppendBound;destruct(lScratchOn st)eqn:On.
 - exact(l_rank_below_node_count st rank h(l_wf_rank hashes st rank WF)Live).
 - exact(l_wf_rank_p hashes st rank WF h(l_live_closed_persistent st h On Live)Live).
Qed.

Theorem l_append_wf_at hashes st rank w :
 LWFAt hashes st rank -> LViewOK st w -> lStoreCapOK st w ->
 lTableFind(lPers st)w=None -> lTableFind(lScr st)w=None ->
 LWFAt hashes(lStoreAppend hashes st w)(lAppendRank st rank).
Proof.
 intros WF Valid Cap MissP MissS.
 set(after:=lStoreAppend hashes st w).
 set(fresh:=lStoreFresh st w).
 assert(NewView:lStoreView after fresh=Some w)by(apply l_append_new_view;exact Cap).
 assert(NewPers:persistent fresh=negb(lScratchOn st))by(apply l_store_fresh_persistent;exact Cap).
 assert(NewRank:lAppendRank st rank fresh=lAppendBound st)by(apply l_append_rank_new;exact Cap).
 assert(Mono:forall h v,lStoreView st h=Some v -> lStoreView after h=Some v).
 { intros h v View;apply l_append_view_mono;exact View. }
 assert(LiveMono:forall h,LLive st h -> LLive after h).
 { intros h[v View];exists v;apply Mono;exact View. }
 assert(Inv:forall h v,lStoreView after h=Some v ->
  lStoreView st h=Some v \/ (h=fresh /\ v=w)).
 { intros h v View;apply(l_append_view_inv hashes st w h v);[exact Cap|exact View]. }
 assert(DerOld:forall h,LLive st h -> lStoreDerived after h=lStoreDerived st h).
 { intros h Live;apply l_append_derived_old;
   [exact(l_wf_sized_p hashes st rank WF)|exact(l_wf_sized_s hashes st rank WF)|exact Live]. }
 assert(DerView:forall v,LLevelViewOK st v ->
  lStoreDerOfView hashes after v=lStoreDerOfView hashes st v).
 { intros v V;apply l_append_der_of_view;
   [exact(l_wf_sized_p hashes st rank WF)|exact(l_wf_sized_s hashes st rank WF)|exact V]. }
 assert(FindP:forall v,lTableFind(lPers after)v=
  if lScratchOn st then lTableFind(lPers st)v else
  if lViewEq v w then Some fresh else lTableFind(lPers st)v).
 { intro v;apply l_append_find_p. }
 assert(FindS:forall v,lTableFind(lScr after)v=
  if lScratchOn st then
   if lViewEq v w then Some fresh else lTableFind(lScr st)v
  else lTableFind(lScr st)v).
 { intro v;apply l_append_find_s. }
 assert(Count:lNodeCount after=Datatypes.S(lNodeCount st))by(apply l_append_count).
 assert(PCount:lTableCount(lPers after)=
  if lScratchOn st then lTableCount(lPers st)else Datatypes.S(lTableCount(lPers st)))
  by(apply l_append_pers_count).
 constructor.
 - exact(l_wf_names hashes st rank WF).
 - intros h v View c Child;destruct(Inv h v View)as[Old|[Same SameV]].
   + destruct(l_wf_children hashes st rank WF h v Old c Child)as[Live[Less Lifetime]].
     split;[apply LiveMono;exact Live|split;[|exact Lifetime]].
     rewrite(l_append_rank_old st rank c Live),
      (l_append_rank_old st rank h(ex_intro _ v Old));exact Less.
   + subst h v;pose proof(lvok_levels st w Valid c Child)as Live.
     split;[apply LiveMono;exact Live|split].
     * rewrite(l_append_rank_old st rank c Live),NewRank.
       exact(l_wf_rank_append_bound hashes st rank c WF Live).
     * intro Pers;rewrite NewPers in Pers;destruct(lScratchOn st)eqn:On;[discriminate|].
       exact(l_live_closed_persistent st c On Live).
 - intros h v View n Child;destruct(Inv h v View)as[Old|[Same SameV]].
   + exact(l_wf_name_children hashes st rank WF h v Old n Child).
   + subst h v;pose proof(lvok_names st w Valid n Child)as Live.
     split;[exact Live|].
     intro Pers;rewrite NewPers in Pers;destruct(lScratchOn st)eqn:On;[discriminate|].
     assert(NameOff:nScratchOn(lNames st)=false).
     { rewrite <-(l_wf_sync hashes st rank WF);exact On. }
     exact(n_live_closed_persistent(lNames st)n NameOff Live).
 - intros h Pers[v View];destruct(Inv h v View)as[Old|[Same SameV]].
   + rewrite(l_append_rank_old st rank h(ex_intro _ v Old)),PCount.
     pose proof(l_wf_rank_p hashes st rank WF h Pers(ex_intro _ v Old))as Less.
     destruct(lScratchOn st);lia.
   + subst h;rewrite NewRank,PCount;unfold lAppendBound.
     rewrite NewPers in Pers;destruct(lScratchOn st);[discriminate|lia].
 - intros h Scr[v View];destruct(Inv h v View)as[Old|[Same SameV]].
   + rewrite(l_append_rank_old st rank h(ex_intro _ v Old)),Count.
     pose proof(l_wf_rank_s hashes st rank WF h Scr(ex_intro _ v Old));lia.
   + subst h;rewrite NewRank,Count;unfold lAppendBound,lNodeCount;
     destruct(lScratchOn st);lia.
 - intros v h;rewrite FindP;destruct(lScratchOn st)eqn:On.
   + split.
     * intro Hit;destruct(proj1(l_wf_cons_p hashes st rank WF v h)Hit)as[View Pers].
       split;[apply Mono;exact View|exact Pers].
     * intros[View Pers];destruct(Inv h v View)as[Old|[Same SameV]].
       -- apply(proj2(l_wf_cons_p hashes st rank WF v h));split;assumption.
       -- subst h;rewrite NewPers in Pers;rewrite ?On in Pers;discriminate.
   + split.
     * destruct(lViewEq v w)eqn:Eq;intro Hit.
       -- apply l_view_eq_law in Eq;subst v;injection Hit as Same;subst h.
          split;[exact NewView|rewrite NewPers;rewrite ?On;reflexivity].
       -- destruct(proj1(l_wf_cons_p hashes st rank WF v h)Hit)as[View Pers].
          split;[apply Mono;exact View|exact Pers].
     * intros[View Pers];destruct(Inv h v View)as[Old|[Same SameV]].
       -- pose proof(proj2(l_wf_cons_p hashes st rank WF v h)(conj Old Pers))as Hit.
          destruct(lViewEq v w)eqn:Eq;[|exact Hit].
          apply l_view_eq_law in Eq;subst v;rewrite MissP in Hit;discriminate.
       -- subst h v;rewrite l_view_eq_refl;reflexivity.
 - intros v h;rewrite FindS;destruct(lScratchOn st)eqn:On.
   + split.
     * destruct(lViewEq v w)eqn:Eq;intro Hit.
       -- apply l_view_eq_law in Eq;subst v;injection Hit as Same;subst h.
          split;[exact NewView|rewrite NewPers;rewrite ?On;reflexivity].
       -- destruct(proj1(l_wf_cons_s hashes st rank WF v h)Hit)as[View Scr].
          split;[apply Mono;exact View|exact Scr].
     * intros[View Scr];destruct(Inv h v View)as[Old|[Same SameV]].
       -- pose proof(proj2(l_wf_cons_s hashes st rank WF v h)(conj Old Scr))as Hit.
          destruct(lViewEq v w)eqn:Eq;[|exact Hit].
          apply l_view_eq_law in Eq;subst v;rewrite MissS in Hit;discriminate.
       -- subst h v;rewrite l_view_eq_refl;reflexivity.
   + split.
     * intro Hit;destruct(proj1(l_wf_cons_s hashes st rank WF v h)Hit)as[View Scr].
       split;[apply Mono;exact View|exact Scr].
     * intros[View Scr];destruct(Inv h v View)as[Old|[Same SameV]].
       -- apply(proj2(l_wf_cons_s hashes st rank WF v h));split;assumption.
       -- subst h;rewrite NewPers in Scr;rewrite ?On in Scr;discriminate.
 - intros v h;rewrite FindS,FindP;destruct(lScratchOn st)eqn:On.
   + destruct(lViewEq v w)eqn:Eq;intro Hit.
     * apply l_view_eq_law in Eq;subst v;exact MissP.
     * exact(l_wf_fresh hashes st rank WF v h Hit).
   + intro Hit;rewrite(l_wf_scratch_off hashes st rank WF On),l_table_find_empty in Hit;discriminate.
 - intros h v View;destruct(Inv h v View)as[Old|[Same SameV]].
   + assert(V:LLevelViewOK st v).
     { intros c Child;exact(proj1(l_wf_children hashes st rank WF h v Old c Child)). }
     rewrite(DerOld h(ex_intro _ v Old)),(DerView v V).
     exact(l_wf_der_exact hashes st rank WF h v Old).
   + subst h v;rewrite(DerView w(lvok_levels st w Valid));apply l_append_derived_new;
     [exact(l_wf_sized_p hashes st rank WF)|exact(l_wf_sized_s hashes st rank WF)|exact Cap].
 - exact(proj1(l_append_sized hashes st w(l_wf_sized_p hashes st rank WF)(l_wf_sized_s hashes st rank WF))).
 - exact(proj2(l_append_sized hashes st w(l_wf_sized_p hashes st rank WF)(l_wf_sized_s hashes st rank WF))).
 - exact(proj1(l_append_cap hashes st w(l_wf_cap_p hashes st rank WF)(l_wf_cap_s hashes st rank WF)Cap)).
 - exact(proj2(l_append_cap hashes st w(l_wf_cap_p hashes st rank WF)(l_wf_cap_s hashes st rank WF)Cap)).
 - intro Off;change(lScratchOn st=false)in Off.
   unfold after;cbn[lStoreAppend lScr];rewrite Off;exact(l_wf_scratch_off hashes st rank WF Off).
 - exact(l_wf_sync hashes st rank WF).
Qed.

(** The public find misses exactly in the source situations needed by the
    append proof. The closed scratch table is obtained from full LWFAt. *)
Theorem l_wf_find_miss_tables hashes st rank w :
 LWFAt hashes st rank -> lStoreFind st w=None ->
 lTableFind(lPers st)w=None /\ lTableFind(lScr st)w=None.
Proof.
 intros WF Miss;unfold lStoreFind in Miss.
 destruct(lTableFind(lPers st)w)eqn:Pers;[discriminate|split;[reflexivity|]].
 destruct(lScratchOn st)eqn:On;[exact Miss|].
 rewrite(l_wf_scratch_off hashes st rank WF On);apply l_table_find_empty.
Qed.
Theorem l_append_wf_miss hashes st rank w :
 LWFAt hashes st rank -> LViewOK st w -> lStoreCapOK st w -> lStoreFind st w=None ->
 LWFAt hashes(lStoreAppend hashes st w)(lAppendRank st rank).
Proof.
 intros WF Valid Cap Miss;destruct(l_wf_find_miss_tables hashes st rank w WF Miss)as[P S].
 exact(l_append_wf_at hashes st rank w WF Valid Cap P S).
Qed.

End AguaLArenaTypedLevelInternWF.
Print Assumptions AguaLArenaTypedLevelInternWF.l_append_wf_at.
Print Assumptions AguaLArenaTypedLevelInternWF.l_append_wf_miss.
