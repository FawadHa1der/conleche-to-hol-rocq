(** All twelve clauses of pinned ConRon/Arena/WF.lean:123-146 NWFAt,
    over the concrete three-table/two-tier NStore. NLive is an existential
    successful actual view, the Prop equivalent of upstream Option.isSome.
    The capacity inequalities use the exact Z embedding of Nat sizes.

    This is the full source clause set, not a weaker replacement invariant:
    child presence/ranks/lifetime, both rank bounds, both cons equivalences,
    scratch freshness, actual stored hash recurrence, both sizing clauses,
    both capacity clauses, and the scratch-off table equation are retained.
    Hash primitives remain quantified, and the string representation is the
    previously documented byte representation; neither native hash equality
    nor validity/correspondence of arbitrary byte lists with Lean String is
    asserted. Physical representation and numeric-word bounds are separate.

    Empty and the real enable/drop operations preserve this complete
    invariant. Cons-hit view/metadata/denotation facts are consequences of
    its structural clauses. There is no full name-interner implementation or
    interning preservation claim in this module. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
 AguaLArenaTypedNameRank AguaLArenaTypedNameOperations.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
 AguaLArenaTypedNameRank AguaLArenaTypedNameOperations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedNameWF.

Record NWFAt (hashes:NameHashPrimitives) (st:NStore) (rank:handle NameKind->nat) : Prop := MakeNWFAt {
 n_wf_children:forall h v,nStoreView st h=Some v -> forall c,In c(nChildren v) ->
  NLive st c /\ (rank c<rank h)%nat /\ (persistent h=true -> persistent c=true);
 n_wf_rank_p:forall h,persistent h=true -> NLive st h ->
  (rank h<nTableCount(nPers st))%nat;
 n_wf_rank_s:forall h,persistent h=false -> NLive st h ->
  (rank h<nNodeCount st)%nat;
 n_wf_cons_p:forall v h,nTableFind(nPers st)v=Some h <->
  (nStoreView st h=Some v /\ persistent h=true);
 n_wf_cons_s:forall v h,nTableFind(nScr st)v=Some h <->
  (nStoreView st h=Some v /\ persistent h=false);
 n_wf_fresh:forall v h,nTableFind(nScr st)v=Some h -> nTableFind(nPers st)v=None;
 n_wf_der_exact:forall h v,nStoreView st h=Some v ->
  nStoreDerived st h=nStoreDerOfView hashes st v;
 n_wf_sized_p:NTablesSized(nPers st);
 n_wf_sized_s:NTablesSized(nScr st);
 n_wf_cap_p:forall v,Z.of_nat(nTableSizeOf(nPers st)v)<=nameIndexCap;
 n_wf_cap_s:forall v,Z.of_nat(nTableSizeOf(nScr st)v)<=nameIndexCap;
 n_wf_scratch_off:nScratchOn st=false -> nScr st=nTablesEmpty
}.

Definition NStoreWF (hashes:NameHashPrimitives) (st:NStore) : Prop :=
 exists rank,NWFAt hashes st rank.

Theorem n_wf_rank hashes st rank : NWFAt hashes st rank -> NRankAt st rank.
Proof.
 intro WF;constructor.
 - exact(n_wf_children hashes st rank WF).
 - exact(n_wf_rank_p hashes st rank WF).
 - exact(n_wf_rank_s hashes st rank WF).
 - exact(n_wf_scratch_off hashes st rank WF).
Qed.

Theorem n_empty_wf_at hashes : NWFAt hashes nStoreEmpty(fun _=>0%nat).
Proof.
 constructor.
 - intros h v View;rewrite n_empty_store_view in View;discriminate.
 - intros h Pers[v View];rewrite n_empty_store_view in View;discriminate.
 - intros h Scr[v View];rewrite n_empty_store_view in View;discriminate.
 - intros v h;rewrite n_table_find_empty,n_empty_store_view.
   split;[discriminate|intros[View _];discriminate].
 - intros v h;rewrite n_table_find_empty,n_empty_store_view.
   split;[discriminate|intros[View _];discriminate].
 - intros v h Hit;rewrite n_table_find_empty in Hit;discriminate.
 - intros h v View;rewrite n_empty_store_view in View;discriminate.
 - apply n_tables_sized_empty.
 - apply n_tables_sized_empty.
 - intro v;change(Z.of_nat(nTableSizeOf nTablesEmpty v)<=nameIndexCap).
   rewrite n_table_size_empty;unfold nameIndexCap;cbn[Z.of_nat];lia.
 - intro v;change(Z.of_nat(nTableSizeOf nTablesEmpty v)<=nameIndexCap).
   rewrite n_table_size_empty;unfold nameIndexCap;cbn[Z.of_nat];lia.
 - intro Off;reflexivity.
Qed.

Theorem n_empty_wf hashes : NStoreWF hashes nStoreEmpty.
Proof. exists(fun _=>0%nat);apply n_empty_wf_at. Qed.

Theorem n_reset_wf_at hashes st rank on :
 NWFAt hashes st rank -> NWFAt hashes(nResetScratch st on)rank.
Proof.
 intro WF;pose proof(n_reset_rank st rank on(n_wf_rank hashes st rank WF))as Ranked.
 constructor.
 - exact(n_rank_children(nResetScratch st on)rank Ranked).
 - exact(n_rank_persistent(nResetScratch st on)rank Ranked).
 - exact(n_rank_scratch(nResetScratch st on)rank Ranked).
 - intros v h.
   change(nTableFind(nPers st)v=Some h <->
    nStoreView(nResetScratch st on)h=Some v /\ persistent h=true).
   rewrite(n_wf_cons_p hashes st rank WF v h),n_view_reset.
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
     destruct(n_wf_children hashes st rank WF h v View c Child)as[Live[Less Lifetime]].
     exact(Lifetime Pers). }
   rewrite(n_derived_reset_persistent st on h Pers),
    (n_der_of_view_congr hashes st(nResetScratch st on)v Children).
   exact(n_wf_der_exact hashes st rank WF h v View).
 - exact(n_wf_sized_p hashes st rank WF).
 - apply n_tables_sized_empty.
 - exact(n_wf_cap_p hashes st rank WF).
 - intro v;change(Z.of_nat(nTableSizeOf nTablesEmpty v)<=nameIndexCap).
   rewrite n_table_size_empty;unfold nameIndexCap;cbn[Z.of_nat];lia.
 - intro Off;reflexivity.
Qed.

(** Full-invariant specialization of upstream wf_of_scr_empty. The flag of
    the new state is arbitrary; neither reset assumes scratch was closed. *)
Theorem n_wf_of_scratch_empty hashes st st' rank :
 NWFAt hashes st rank -> nPers st'=nPers st -> nScr st'=nTablesEmpty ->
 NWFAt hashes st' rank.
Proof.
 intros WF Pers Empty.
 assert(Reset:st'=nResetScratch st(nScratchOn st')).
 { destruct st' as[p s on];cbn[nPers nScr nScratchOn]in Pers,Empty|-*.
   subst p s;reflexivity. }
 rewrite Reset;apply n_reset_wf_at;exact WF.
Qed.

Theorem n_enable_wf_at hashes st rank :
 NWFAt hashes st rank -> NWFAt hashes(nEnableScratch st)rank.
Proof. exact(n_reset_wf_at hashes st rank true). Qed.
Theorem n_drop_wf_at hashes st rank :
 NWFAt hashes st rank -> NWFAt hashes(nDropScratch st)rank.
Proof. exact(n_reset_wf_at hashes st rank false). Qed.
Theorem n_enable_wf hashes st : NStoreWF hashes st -> NStoreWF hashes(nEnableScratch st).
Proof. intros[rank WF];exists rank;apply n_enable_wf_at;exact WF. Qed.
Theorem n_drop_wf hashes st : NStoreWF hashes st -> NStoreWF hashes(nDropScratch st).
Proof. intros[rank WF];exists rank;apply n_drop_wf_at;exact WF. Qed.

Theorem n_wf_find_view hashes st rank v h :
 NWFAt hashes st rank -> nStoreFind st v=Some h -> nStoreView st h=Some v.
Proof.
 intros WF Hit;unfold nStoreFind in Hit.
 destruct(nTableFind(nPers st)v)as[found|]eqn:Pers.
 - injection Hit as Same;subst found.
   exact(proj1(proj1(n_wf_cons_p hashes st rank WF v h)Pers)).
 - destruct(nScratchOn st);[|discriminate].
   exact(proj1(proj1(n_wf_cons_s hashes st rank WF v h)Hit)).
Qed.

Theorem n_wf_find_iff hashes st rank v h : NWFAt hashes st rank ->
 (nStoreFind st v=Some h <-> nStoreView st h=Some v).
Proof.
 intro WF;split.
 - intro Hit;exact(n_wf_find_view hashes st rank v h WF Hit).
 - intro View;destruct(persistent h)eqn:Tier.
   + apply n_store_find_persistent.
     apply(proj2(n_wf_cons_p hashes st rank WF v h));split;assumption.
   + assert(Hit:nTableFind(nScr st)v=Some h).
     { apply(proj2(n_wf_cons_s hashes st rank WF v h));split;assumption. }
     pose proof(n_wf_fresh hashes st rank WF v h Hit)as Miss.
     assert(On:nScratchOn st=true).
     { destruct(nScratchOn st)eqn:Mode;[reflexivity|].
       unfold nStoreView in View;rewrite Tier,Mode in View;discriminate. }
     exact(n_store_find_scratch st v h Miss On Hit).
Qed.

Theorem n_wf_persistent_hit hashes st rank v h :
 NWFAt hashes st rank -> nTableFind(nPers st)v=Some h ->
 nStoreView st h=Some v /\ persistent h=true /\
 nStoreDerived st h=nStoreDerOfView hashes st v.
Proof.
 intros WF Hit;destruct(proj1(n_wf_cons_p hashes st rank WF v h)Hit)as[View Pers].
 split;[exact View|split;[exact Pers|exact(n_wf_der_exact hashes st rank WF h v View)]].
Qed.

Theorem n_wf_scratch_hit hashes st rank v h :
 NWFAt hashes st rank -> nTableFind(nScr st)v=Some h ->
 nStoreView st h=Some v /\ persistent h=false /\ nTableFind(nPers st)v=None /\
 nStoreDerived st h=nStoreDerOfView hashes st v.
Proof.
 intros WF Hit;destruct(proj1(n_wf_cons_s hashes st rank WF v h)Hit)as[View Scr].
 split;[exact View|split;[exact Scr|split]].
 - exact(n_wf_fresh hashes st rank WF v h Hit).
 - exact(n_wf_der_exact hashes st rank WF h v View).
Qed.

Theorem n_wf_find_metadata hashes st rank v h :
 NWFAt hashes st rank -> nStoreFind st v=Some h ->
 nStoreView st h=Some v /\ nStoreDerived st h=nStoreDerOfView hashes st v.
Proof.
 intros WF Hit;pose proof(n_wf_find_view hashes st rank v h WF Hit)as View.
 split;[exact View|exact(n_wf_der_exact hashes st rank WF h v View)].
Qed.

Theorem n_wf_find_denotation hashes st rank v h :
 NWFAt hashes st rank -> nStoreFind st v=Some h -> nDenote st h=nDenoteView st v.
Proof.
 intros WF Hit;apply n_denote_unfold with(rank:=rank).
 - exact(n_wf_rank hashes st rank WF).
 - exact(n_wf_find_view hashes st rank v h WF Hit).
Qed.

Theorem n_wf_find_denotes hashes st rank v h :
 NWFAt hashes st rank -> nStoreFind st v=Some h -> exists name,nDenote st h=Some name.
Proof.
 intros WF Hit;apply n_denote_live with(rank:=rank).
 - exact(n_wf_rank hashes st rank WF).
 - exists v;exact(n_wf_find_view hashes st rank v h WF Hit).
Qed.

Theorem n_wf_denote_enable_persistent hashes st rank h :
 NWFAt hashes st rank -> persistent h=true -> nDenote(nEnableScratch st)h=nDenote st h.
Proof.
 intros WF Pers;exact(n_denote_enable_persistent st rank h(n_wf_rank hashes st rank WF)Pers).
Qed.
Theorem n_wf_denote_drop_persistent hashes st rank h :
 NWFAt hashes st rank -> persistent h=true -> nDenote(nDropScratch st)h=nDenote st h.
Proof.
 intros WF Pers;exact(n_denote_drop_persistent st rank h(n_wf_rank hashes st rank WF)Pers).
Qed.

End AguaLArenaTypedNameWF.
Print Assumptions AguaLArenaTypedNameWF.n_empty_wf.
Print Assumptions AguaLArenaTypedNameWF.n_wf_of_scratch_empty.
Print Assumptions AguaLArenaTypedNameWF.n_enable_wf.
Print Assumptions AguaLArenaTypedNameWF.n_drop_wf.
Print Assumptions AguaLArenaTypedNameWF.n_wf_persistent_hit.
Print Assumptions AguaLArenaTypedNameWF.n_wf_scratch_hit.
Print Assumptions AguaLArenaTypedNameWF.n_wf_find_metadata.
Print Assumptions AguaLArenaTypedNameWF.n_wf_find_denotes.
Print Assumptions AguaLArenaTypedNameWF.n_wf_denote_drop_persistent.
