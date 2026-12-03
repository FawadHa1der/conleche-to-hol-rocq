(** Source-only preparation; not compiled or kernel accepted.
    This is the exact eleven-clause NWFAt' of pinned ConRon/Arena/WF.lean:
    only freshness is omitted during promotion. The accepted twelve-clause
    NWFAt is unchanged. In particular consS and scratch-off remain required.

    Reset/drop below are the actual typed store-value operations. Their
    proofs restore full NWFAt and persistent canonical denotation without
    assuming freshness of the input. They do not execute pool_copy0,
    pi_nstr, promoteN or physical scratch reset. A flag-cleared state with
    retained scratch rows does not satisfy this transient invariant; its
    physical execution still needs a separately related saved-flag bracket. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
 AguaLArenaTypedNameRank AguaLArenaTypedNameOperations AguaLArenaTypedNameWF.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
 AguaLArenaTypedNameRank AguaLArenaTypedNameOperations AguaLArenaTypedNameWF.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedNamePromotionWF.

Record NPromotionWFAt (hashes:NameHashPrimitives) (st:NStore)
 (rank:handle NameKind->nat) : Prop := MakeNPromotionWFAt {
 n_promotion_children:forall h v,nStoreView st h=Some v -> forall c,In c(nChildren v) ->
  NLive st c /\ (rank c<rank h)%nat /\ (persistent h=true -> persistent c=true);
 n_promotion_rank_p:forall h,persistent h=true -> NLive st h ->
  (rank h<nTableCount(nPers st))%nat;
 n_promotion_rank_s:forall h,persistent h=false -> NLive st h ->
  (rank h<nNodeCount st)%nat;
 n_promotion_cons_p:forall v h,nTableFind(nPers st)v=Some h <->
  (nStoreView st h=Some v /\ persistent h=true);
 n_promotion_cons_s:forall v h,nTableFind(nScr st)v=Some h <->
  (nStoreView st h=Some v /\ persistent h=false);
 n_promotion_der_exact:forall h v,nStoreView st h=Some v ->
  nStoreDerived st h=nStoreDerOfView hashes st v;
 n_promotion_sized_p:NTablesSized(nPers st);
 n_promotion_sized_s:NTablesSized(nScr st);
 n_promotion_cap_p:forall v,Z.of_nat(nTableSizeOf(nPers st)v)<=nameIndexCap;
 n_promotion_cap_s:forall v,Z.of_nat(nTableSizeOf(nScr st)v)<=nameIndexCap;
 n_promotion_scratch_off:nScratchOn st=false -> nScr st=nTablesEmpty
}.

Definition NPromotionWF hashes st : Prop := exists rank,NPromotionWFAt hashes st rank.

Theorem n_promotion_of_full hashes st rank :
 NWFAt hashes st rank -> NPromotionWFAt hashes st rank.
Proof.
 intro WF;constructor.
 - exact(n_wf_children hashes st rank WF).
 - exact(n_wf_rank_p hashes st rank WF).
 - exact(n_wf_rank_s hashes st rank WF).
 - exact(n_wf_cons_p hashes st rank WF).
 - exact(n_wf_cons_s hashes st rank WF).
 - exact(n_wf_der_exact hashes st rank WF).
 - exact(n_wf_sized_p hashes st rank WF).
 - exact(n_wf_sized_s hashes st rank WF).
 - exact(n_wf_cap_p hashes st rank WF).
 - exact(n_wf_cap_s hashes st rank WF).
 - exact(n_wf_scratch_off hashes st rank WF).
Qed.

(** Precisely the missing clause recovers the original full invariant. *)
Theorem n_promotion_with_fresh hashes st rank :
 NPromotionWFAt hashes st rank ->
 (forall v h,nTableFind(nScr st)v=Some h -> nTableFind(nPers st)v=None) ->
 NWFAt hashes st rank.
Proof.
 intros WF Fresh;constructor.
 - exact(n_promotion_children hashes st rank WF).
 - exact(n_promotion_rank_p hashes st rank WF).
 - exact(n_promotion_rank_s hashes st rank WF).
 - exact(n_promotion_cons_p hashes st rank WF).
 - exact(n_promotion_cons_s hashes st rank WF).
 - exact Fresh.
 - exact(n_promotion_der_exact hashes st rank WF).
 - exact(n_promotion_sized_p hashes st rank WF).
 - exact(n_promotion_sized_s hashes st rank WF).
 - exact(n_promotion_cap_p hashes st rank WF).
 - exact(n_promotion_cap_s hashes st rank WF).
 - exact(n_promotion_scratch_off hashes st rank WF).
Qed.

Theorem n_promotion_rank hashes st rank :
 NPromotionWFAt hashes st rank -> NRankAt st rank.
Proof.
 intro WF;constructor.
 - exact(n_promotion_children hashes st rank WF).
 - exact(n_promotion_rank_p hashes st rank WF).
 - exact(n_promotion_rank_s hashes st rank WF).
 - exact(n_promotion_scratch_off hashes st rank WF).
Qed.

Theorem n_promotion_reset_full hashes st rank on :
 NPromotionWFAt hashes st rank -> NWFAt hashes(nResetScratch st on)rank.
Proof.
 intro WF;pose proof(n_reset_rank st rank on(n_promotion_rank hashes st rank WF))as Ranked.
 constructor.
 - exact(n_rank_children(nResetScratch st on)rank Ranked).
 - exact(n_rank_persistent(nResetScratch st on)rank Ranked).
 - exact(n_rank_scratch(nResetScratch st on)rank Ranked).
 - intros v h.
   change(nTableFind(nPers st)v=Some h <->
    nStoreView(nResetScratch st on)h=Some v /\ persistent h=true).
   rewrite(n_promotion_cons_p hashes st rank WF v h),n_view_reset.
   destruct(persistent h);[reflexivity|].
   split;intros[View Bad];discriminate.
 - intros v h.
   change(nTableFind nTablesEmpty v=Some h <->
    nStoreView(nResetScratch st on)h=Some v /\ persistent h=false).
   rewrite n_table_find_empty,n_view_reset;split;[discriminate|].
   intros[View Scr];rewrite Scr in View;discriminate.
 - intros v h Hit;change(nTableFind nTablesEmpty v=Some h)in Hit.
   rewrite n_table_find_empty in Hit;discriminate.
 - intros h v View;rewrite n_view_reset in View.
   destruct(persistent h)eqn:Pers;[|discriminate].
   assert(Children:forall c,In c(nChildren v) ->
    nStoreDerived(nResetScratch st on)c=nStoreDerived st c).
   { intros c Child;apply n_derived_reset_persistent.
     destruct(n_promotion_children hashes st rank WF h v View c Child)as[Live[Less Lifetime]].
     exact(Lifetime Pers). }
   rewrite(n_derived_reset_persistent st on h Pers),
    (n_der_of_view_congr hashes st(nResetScratch st on)v Children).
   exact(n_promotion_der_exact hashes st rank WF h v View).
 - exact(n_promotion_sized_p hashes st rank WF).
 - apply n_tables_sized_empty.
 - exact(n_promotion_cap_p hashes st rank WF).
 - intro v;change(Z.of_nat(nTableSizeOf nTablesEmpty v)<=nameIndexCap).
   rewrite n_table_size_empty;unfold nameIndexCap;cbn[Z.of_nat];lia.
 - intro Off;reflexivity.
Qed.

Theorem n_promotion_drop_full hashes st rank :
 NPromotionWFAt hashes st rank -> NWFAt hashes(nDropScratch st)rank.
Proof. exact(n_promotion_reset_full hashes st rank false). Qed.

Theorem n_promotion_drop_store_wf hashes st :
 NPromotionWF hashes st -> NStoreWF hashes(nDropScratch st).
Proof. intros[rank WF];exists rank;apply n_promotion_drop_full;exact WF. Qed.

Theorem n_promotion_drop_denotation hashes st rank h :
 NPromotionWFAt hashes st rank -> persistent h=true ->
 nDenote(nDropScratch st)h=nDenote st h.
Proof.
 intros WF Pers;exact(n_denote_drop_persistent st rank h(n_promotion_rank hashes st rank WF)Pers).
Qed.

End AguaLArenaTypedNamePromotionWF.
Print Assumptions AguaLArenaTypedNamePromotionWF.n_promotion_of_full.
Print Assumptions AguaLArenaTypedNamePromotionWF.n_promotion_with_fresh.
Print Assumptions AguaLArenaTypedNamePromotionWF.n_promotion_reset_full.
Print Assumptions AguaLArenaTypedNamePromotionWF.n_promotion_drop_full.
Print Assumptions AguaLArenaTypedNamePromotionWF.n_promotion_drop_denotation.
