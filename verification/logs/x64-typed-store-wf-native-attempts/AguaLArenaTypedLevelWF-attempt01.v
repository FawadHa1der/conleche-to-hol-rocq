(** All fifteen clauses of pinned ConRon/Arena/WF.lean:154-180 LWFAt,
    over the concrete five-table/two-tier LStore and its actual nested
    NStore. The ns field retains the FULL NStoreWF clause set, using the
    same hash primitives as level derOfView. This full invariant projects
    to LRankAt; it does not replace the omitted clauses by semantic readback.

    Cons equivalence, freshness, complete stored LDer equality, all derived
    column lengths, exact capacities and nested scratch synchronization are
    retained. Empty and actual nested enable/drop preserve this invariant.
    Cons-hit view/metadata and canonical denotation are then consequences.

    Hash realization, valid source String encoding and machine numeric
    representability remain explicit boundaries. Physical representation,
    level interning preservation, promotion and full checker execution are
    separate obligations, not asserted by this source store invariant. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameRank AguaLArenaTypedNameOperations AguaLArenaTypedNameWF
 AguaLArenaTypedLevelDenotation AguaLArenaTypedLevelRank AguaLArenaTypedLevelOperations.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameRank AguaLArenaTypedNameOperations AguaLArenaTypedNameWF
 AguaLArenaTypedLevelDenotation AguaLArenaTypedLevelRank AguaLArenaTypedLevelOperations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedLevelWF.

Record LWFAt (hashes:NameHashPrimitives) (st:LStore) (rank:handle LevelKind->nat) : Prop := MakeLWFAt {
 l_wf_names:NStoreWF hashes(lNames st);
 l_wf_children:forall h v,lStoreView st h=Some v -> forall c,In c(lChildren v) ->
  LLive st c /\ (rank c<rank h)%nat /\ (persistent h=true -> persistent c=true);
 l_wf_name_children:forall h v,lStoreView st h=Some v -> forall n,In n(lNameChildren v) ->
  NLive(lNames st)n /\ (persistent h=true -> persistent n=true);
 l_wf_rank_p:forall h,persistent h=true -> LLive st h ->
  (rank h<lTableCount(lPers st))%nat;
 l_wf_rank_s:forall h,persistent h=false -> LLive st h ->
  (rank h<lNodeCount st)%nat;
 l_wf_cons_p:forall v h,lTableFind(lPers st)v=Some h <->
  (lStoreView st h=Some v /\ persistent h=true);
 l_wf_cons_s:forall v h,lTableFind(lScr st)v=Some h <->
  (lStoreView st h=Some v /\ persistent h=false);
 l_wf_fresh:forall v h,lTableFind(lScr st)v=Some h -> lTableFind(lPers st)v=None;
 l_wf_der_exact:forall h v,lStoreView st h=Some v ->
  lStoreDerived st h=lStoreDerOfView hashes st v;
 l_wf_sized_p:LTablesSized(lPers st);
 l_wf_sized_s:LTablesSized(lScr st);
 l_wf_cap_p:forall v,Z.of_nat(lTableSizeOf(lPers st)v)<=levelIndexCap;
 l_wf_cap_s:forall v,Z.of_nat(lTableSizeOf(lScr st)v)<=levelIndexCap;
 l_wf_scratch_off:lScratchOn st=false -> lScr st=lTablesEmpty;
 l_wf_sync:lScratchOn st=nScratchOn(lNames st)
}.

Definition LStoreWF (hashes:NameHashPrimitives) (st:LStore) : Prop :=
 exists rank,LWFAt hashes st rank.

Theorem l_wf_rank hashes st rank : LWFAt hashes st rank -> LRankAt st rank.
Proof.
 intro WF;constructor.
 - destruct(l_wf_names hashes st rank WF)as[nameRank Names].
   exists nameRank;exact(n_wf_rank hashes(lNames st)nameRank Names).
 - exact(l_wf_children hashes st rank WF).
 - exact(l_wf_name_children hashes st rank WF).
 - exact(l_wf_rank_p hashes st rank WF).
 - exact(l_wf_rank_s hashes st rank WF).
 - exact(l_wf_scratch_off hashes st rank WF).
 - exact(l_wf_sync hashes st rank WF).
Qed.

Theorem l_store_wf_rank hashes st : LStoreWF hashes st -> LStoreRanked st.
Proof. intros[rank WF];exists rank;exact(l_wf_rank hashes st rank WF). Qed.

Theorem l_empty_wf_at hashes : LWFAt hashes lStoreEmpty(fun _=>0%nat).
Proof.
 constructor.
 - apply n_empty_wf.
 - intros h v View;rewrite l_empty_store_view in View;discriminate.
 - intros h v View;rewrite l_empty_store_view in View;discriminate.
 - intros h Pers[v View];rewrite l_empty_store_view in View;discriminate.
 - intros h Scr[v View];rewrite l_empty_store_view in View;discriminate.
 - intros v h;rewrite l_table_find_empty,l_empty_store_view.
   split;[discriminate|intros[View _];discriminate].
 - intros v h;rewrite l_table_find_empty,l_empty_store_view.
   split;[discriminate|intros[View _];discriminate].
 - intros v h Hit;rewrite l_table_find_empty in Hit;discriminate.
 - intros h v View;rewrite l_empty_store_view in View;discriminate.
 - apply l_tables_sized_empty.
 - apply l_tables_sized_empty.
 - intro v;change(Z.of_nat(lTableSizeOf lTablesEmpty v)<=levelIndexCap).
   rewrite l_table_size_empty;unfold levelIndexCap;cbn[Z.of_nat];lia.
 - intro v;change(Z.of_nat(lTableSizeOf lTablesEmpty v)<=levelIndexCap).
   rewrite l_table_size_empty;unfold levelIndexCap;cbn[Z.of_nat];lia.
 - intro Off;reflexivity.
 - reflexivity.
Qed.

Theorem l_empty_wf hashes : LStoreWF hashes lStoreEmpty.
Proof. exists(fun _=>0%nat);apply l_empty_wf_at. Qed.

Theorem l_reset_wf_at hashes st rank on :
 LWFAt hashes st rank -> LWFAt hashes(lResetScratch st on)rank.
Proof.
 intro WF;pose proof(l_reset_rank st rank on(l_wf_rank hashes st rank WF))as Ranked.
 constructor.
 - destruct(l_wf_names hashes st rank WF)as[nameRank Names].
   exists nameRank;apply n_reset_wf_at;exact Names.
 - exact(l_rank_children(lResetScratch st on)rank Ranked).
 - exact(l_rank_name_children(lResetScratch st on)rank Ranked).
 - exact(l_rank_persistent(lResetScratch st on)rank Ranked).
 - exact(l_rank_scratch(lResetScratch st on)rank Ranked).
 - intros v h.
   change(lTableFind(lPers st)v=Some h <->
    lStoreView(lResetScratch st on)h=Some v /\ persistent h=true).
   rewrite(l_wf_cons_p hashes st rank WF v h),l_view_reset.
   destruct(persistent h);[reflexivity|].
   split;intros[View Bad];discriminate.
 - intros v h.
   change(lTableFind lTablesEmpty v=Some h <->
    lStoreView(lResetScratch st on)h=Some v /\ persistent h=false).
   rewrite l_table_find_empty,l_view_reset;split;[discriminate|].
   intros[View Scr];rewrite Scr in View;discriminate.
 - intros v h Hit;change(lTableFind lTablesEmpty v=Some h)in Hit.
   rewrite l_table_find_empty in Hit;discriminate.
 - intros h v View;rewrite l_view_reset in View.
   destruct(persistent h)eqn:Pers;[|discriminate].
   assert(Children:forall c,In c(lChildren v) ->
    lStoreDerived(lResetScratch st on)c=lStoreDerived st c).
   { intros c Child;apply l_derived_reset_persistent.
     destruct(l_wf_children hashes st rank WF h v View c Child)as[Live[Less Lifetime]].
     exact(Lifetime Pers). }
   assert(Names:forall n,In n(lNameChildren v) ->
    nStoreDerived(lNames(lResetScratch st on))n=nStoreDerived(lNames st)n).
   { intros n Child;apply n_derived_reset_persistent.
     destruct(l_wf_name_children hashes st rank WF h v View n Child)as[Live Lifetime].
     exact(Lifetime Pers). }
   rewrite(l_derived_reset_persistent st on h Pers),
    (l_der_of_view_congr hashes st(lResetScratch st on)v Children Names).
   exact(l_wf_der_exact hashes st rank WF h v View).
 - exact(l_wf_sized_p hashes st rank WF).
 - apply l_tables_sized_empty.
 - exact(l_wf_cap_p hashes st rank WF).
 - intro v;change(Z.of_nat(lTableSizeOf lTablesEmpty v)<=levelIndexCap).
   rewrite l_table_size_empty;unfold levelIndexCap;cbn[Z.of_nat];lia.
 - intro Off;reflexivity.
 - reflexivity.
Qed.

Theorem l_enable_wf_at hashes st rank :
 LWFAt hashes st rank -> LWFAt hashes(lEnableScratch st)rank.
Proof. exact(l_reset_wf_at hashes st rank true). Qed.
Theorem l_drop_wf_at hashes st rank :
 LWFAt hashes st rank -> LWFAt hashes(lDropScratch st)rank.
Proof. exact(l_reset_wf_at hashes st rank false). Qed.
Theorem l_enable_wf hashes st : LStoreWF hashes st -> LStoreWF hashes(lEnableScratch st).
Proof. intros[rank WF];exists rank;apply l_enable_wf_at;exact WF. Qed.
Theorem l_drop_wf hashes st : LStoreWF hashes st -> LStoreWF hashes(lDropScratch st).
Proof. intros[rank WF];exists rank;apply l_drop_wf_at;exact WF. Qed.

Theorem l_wf_find_view hashes st rank v h :
 LWFAt hashes st rank -> lStoreFind st v=Some h -> lStoreView st h=Some v.
Proof.
 intros WF Hit;unfold lStoreFind in Hit.
 destruct(lTableFind(lPers st)v)as[found|]eqn:Pers.
 - injection Hit as Same;subst found.
   exact(proj1(proj1(l_wf_cons_p hashes st rank WF v h)Pers)).
 - destruct(lScratchOn st);[|discriminate].
   exact(proj1(proj1(l_wf_cons_s hashes st rank WF v h)Hit)).
Qed.

Theorem l_wf_find_iff hashes st rank v h : LWFAt hashes st rank ->
 (lStoreFind st v=Some h <-> lStoreView st h=Some v).
Proof.
 intro WF;split.
 - intro Hit;exact(l_wf_find_view hashes st rank v h WF Hit).
 - intro View;destruct(persistent h)eqn:Tier.
   + apply l_store_find_persistent.
     apply(proj2(l_wf_cons_p hashes st rank WF v h));split;assumption.
   + assert(Hit:lTableFind(lScr st)v=Some h).
     { apply(proj2(l_wf_cons_s hashes st rank WF v h));split;assumption. }
     pose proof(l_wf_fresh hashes st rank WF v h Hit)as Miss.
     assert(On:lScratchOn st=true).
     { destruct(lScratchOn st)eqn:Mode;[reflexivity|].
       unfold lStoreView in View;rewrite Tier,Mode in View;discriminate. }
     exact(l_store_find_scratch st v h Miss On Hit).
Qed.

Theorem l_wf_persistent_hit hashes st rank v h :
 LWFAt hashes st rank -> lTableFind(lPers st)v=Some h ->
 lStoreView st h=Some v /\ persistent h=true /\
 lStoreDerived st h=lStoreDerOfView hashes st v.
Proof.
 intros WF Hit;destruct(proj1(l_wf_cons_p hashes st rank WF v h)Hit)as[View Pers].
 split;[exact View|split;[exact Pers|exact(l_wf_der_exact hashes st rank WF h v View)]].
Qed.

Theorem l_wf_scratch_hit hashes st rank v h :
 LWFAt hashes st rank -> lTableFind(lScr st)v=Some h ->
 lStoreView st h=Some v /\ persistent h=false /\ lTableFind(lPers st)v=None /\
 lStoreDerived st h=lStoreDerOfView hashes st v.
Proof.
 intros WF Hit;destruct(proj1(l_wf_cons_s hashes st rank WF v h)Hit)as[View Scr].
 split;[exact View|split;[exact Scr|split]].
 - exact(l_wf_fresh hashes st rank WF v h Hit).
 - exact(l_wf_der_exact hashes st rank WF h v View).
Qed.

Theorem l_wf_find_metadata hashes st rank v h :
 LWFAt hashes st rank -> lStoreFind st v=Some h ->
 lStoreView st h=Some v /\ lStoreDerived st h=lStoreDerOfView hashes st v.
Proof.
 intros WF Hit;pose proof(l_wf_find_view hashes st rank v h WF Hit)as View.
 split;[exact View|exact(l_wf_der_exact hashes st rank WF h v View)].
Qed.

Theorem l_wf_find_denotation hashes st rank v h :
 LWFAt hashes st rank -> lStoreFind st v=Some h -> lDenote st h=lDenoteView st v.
Proof.
 intros WF Hit;apply l_denote_unfold with(rank:=rank).
 - exact(l_wf_rank hashes st rank WF).
 - exact(l_wf_find_view hashes st rank v h WF Hit).
Qed.

Theorem l_wf_find_denotes hashes st rank v h :
 LWFAt hashes st rank -> lStoreFind st v=Some h -> exists level,lDenote st h=Some level.
Proof.
 intros WF Hit;apply l_denote_live with(rank:=rank).
 - exact(l_wf_rank hashes st rank WF).
 - exists v;exact(l_wf_find_view hashes st rank v h WF Hit).
Qed.

Theorem l_wf_denote_live hashes st rank h :
 LWFAt hashes st rank -> LLive st h -> exists level,lDenote st h=Some level.
Proof.
 intros WF Live;exact(l_denote_live st rank h(l_wf_rank hashes st rank WF)Live).
Qed.

Theorem l_wf_denote_success_canonical hashes st rank fuel h level :
 LWFAt hashes st rank -> lDenoteAux st fuel h=Some level -> lDenote st h=Some level.
Proof.
 intros WF Read;exact(l_denote_aux_success_canonical st rank fuel h level(l_wf_rank hashes st rank WF)Read).
Qed.

Theorem l_wf_denote_enable_persistent hashes st rank h :
 LWFAt hashes st rank -> persistent h=true -> lDenote(lEnableScratch st)h=lDenote st h.
Proof.
 intros WF Pers;exact(l_denote_enable_persistent st rank h(l_wf_rank hashes st rank WF)Pers).
Qed.
Theorem l_wf_denote_drop_persistent hashes st rank h :
 LWFAt hashes st rank -> persistent h=true -> lDenote(lDropScratch st)h=lDenote st h.
Proof.
 intros WF Pers;exact(l_denote_drop_persistent st rank h(l_wf_rank hashes st rank WF)Pers).
Qed.

End AguaLArenaTypedLevelWF.
Print Assumptions AguaLArenaTypedLevelWF.l_wf_rank.
Print Assumptions AguaLArenaTypedLevelWF.l_empty_wf.
Print Assumptions AguaLArenaTypedLevelWF.l_enable_wf.
Print Assumptions AguaLArenaTypedLevelWF.l_drop_wf.
Print Assumptions AguaLArenaTypedLevelWF.l_wf_persistent_hit.
Print Assumptions AguaLArenaTypedLevelWF.l_wf_scratch_hit.
Print Assumptions AguaLArenaTypedLevelWF.l_wf_find_metadata.
Print Assumptions AguaLArenaTypedLevelWF.l_wf_find_denotes.
Print Assumptions AguaLArenaTypedLevelWF.l_wf_denote_success_canonical.
Print Assumptions AguaLArenaTypedLevelWF.l_wf_denote_drop_persistent.
