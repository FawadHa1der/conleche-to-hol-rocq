(** The full twelve-clause LsWF from pinned ConRon/Arena/WF.lean:189-211.
    The actual existing LsStore operations are reused: separate cons tables,
    persistent-first lookup, full LDer metadata, and the checked interner.
    Nested levels satisfy FULL LStoreWF, whose nested names satisfy full
    NStoreWF, all using the same explicit nameMixHash primitive. The list
    recurrence remains the existing lsDerOfView (base 13, recursive mix/OR).

    List nodes have no list children, rank, or fuel. lchildOK supplies live
    level children and persistent-child lifetime. Both cons equivalences,
    freshness, derived equality, both sizing/capacity clauses, scratch-off
    emptiness and nested flag synchronization are retained exactly.

    Empty and actual nested enable/drop preserve the full invariant; lookup
    view/metadata/denotation follow from it. Only the existing-hit branch of
    checked interning is specialized here. Full interning WF preservation,
    promotion, hash/String realization, reachable physical representation
    and native execution remain separate obligations. No arbitrary cons
    correctness or semantic readback is introduced as an invariant premise. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaUniverseListKeys AguaLArenaUniverseListTables
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedLevelDenotation AguaLArenaTypedLevelRank AguaLArenaTypedLevelOperations
 AguaLArenaTypedLevelWF AguaLArenaTypedLsStore AguaLArenaTypedLsDenotation AguaLArenaTypedLsRank.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaUniverseListKeys AguaLArenaUniverseListTables
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedLevelDenotation AguaLArenaTypedLevelRank AguaLArenaTypedLevelOperations
 AguaLArenaTypedLevelWF AguaLArenaTypedLsStore AguaLArenaTypedLsDenotation AguaLArenaTypedLsRank.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedLsWF.

(** Exact source LsTables.find?/sizeOf/Sized and the Z embedding of idxCap.
    The single table's constructor size does not depend on the list key. *)
Definition lsTableFind (tb:LsTables) (key:LsNodeView) : option(handle LevelsKind) :=
 find levelListEq tb key.
Definition lsTableSizeOf (tb:LsTables) (_:LsNodeView) : nat := List.length(nodes tb).
Definition LsTablesSized (tb:LsTables) : Prop := List.length(derived tb)=List.length(nodes tb).
Definition lsIndexCap : Z := 67108864.
Definition lsStoreCapOK (st:LsStore) (key:LsNodeView) : Prop :=
 Z.of_nat(lsTableSizeOf(if lsScratchOn st then lsScr st else lsPers st)key)<lsIndexCap.

Record LsWF (hashes:NameHashPrimitives) (st:LsStore) : Prop := MakeLsWF {
 ls_wf_levels:LStoreWF hashes(lsLevels st);
 ls_wf_children:forall h key,lsStoreView st h=Some key -> forall c,In c key ->
  LLive(lsLevels st)c /\ (persistent h=true -> persistent c=true);
 ls_wf_cons_p:forall key h,lsTableFind(lsPers st)key=Some h <->
  (lsStoreView st h=Some key /\ persistent h=true);
 ls_wf_cons_s:forall key h,lsTableFind(lsScr st)key=Some h <->
  (lsStoreView st h=Some key /\ persistent h=false);
 ls_wf_fresh:forall key h,lsTableFind(lsScr st)key=Some h -> lsTableFind(lsPers st)key=None;
 ls_wf_der_exact:forall h key,lsStoreView st h=Some key ->
  lsStoreDerived st h=lsDerOfView(nameMixHash hashes)st key;
 ls_wf_sized_p:LsTablesSized(lsPers st);
 ls_wf_sized_s:LsTablesSized(lsScr st);
 ls_wf_cap_p:forall key,Z.of_nat(lsTableSizeOf(lsPers st)key)<=lsIndexCap;
 ls_wf_cap_s:forall key,Z.of_nat(lsTableSizeOf(lsScr st)key)<=lsIndexCap;
 ls_wf_scratch_off:lsScratchOn st=false -> lsScr st=lsTablesEmpty;
 ls_wf_sync:lsScratchOn st=lScratchOn(lsLevels st)
}.
Definition LsStoreWF (hashes:NameHashPrimitives) (st:LsStore) : Prop := LsWF hashes st.

Theorem ls_wf_rank hashes st : LsWF hashes st -> LsRankInvariant st.
Proof.
 intro WF;constructor.
 - exact(l_store_wf_rank hashes(lsLevels st)(ls_wf_levels hashes st WF)).
 - exact(ls_wf_children hashes st WF).
 - exact(ls_wf_scratch_off hashes st WF).
 - exact(ls_wf_sync hashes st WF).
Qed.

Theorem ls_table_find_empty key : lsTableFind lsTablesEmpty key=None.
Proof. reflexivity. Qed.
Theorem ls_table_size_empty key : lsTableSizeOf lsTablesEmpty key=0%nat.
Proof. reflexivity. Qed.
Theorem ls_tables_sized_empty : LsTablesSized lsTablesEmpty.
Proof. reflexivity. Qed.

Theorem ls_empty_wf hashes : LsWF hashes lsStoreEmpty.
Proof.
 constructor.
 - apply l_empty_wf.
 - intros h key View;rewrite ls_empty_store_view in View;discriminate.
 - intros key h;rewrite ls_table_find_empty,ls_empty_store_view.
   split;[discriminate|intros[View _];discriminate].
 - intros key h;rewrite ls_table_find_empty,ls_empty_store_view.
   split;[discriminate|intros[View _];discriminate].
 - intros key h Hit;rewrite ls_table_find_empty in Hit;discriminate.
 - intros h key View;rewrite ls_empty_store_view in View;discriminate.
 - apply ls_tables_sized_empty.
 - apply ls_tables_sized_empty.
 - intro key;change(Z.of_nat(lsTableSizeOf lsTablesEmpty key)<=lsIndexCap).
   rewrite ls_table_size_empty;unfold lsIndexCap;cbn[Z.of_nat];lia.
 - intro key;change(Z.of_nat(lsTableSizeOf lsTablesEmpty key)<=lsIndexCap).
   rewrite ls_table_size_empty;unfold lsIndexCap;cbn[Z.of_nat];lia.
 - intro Off;reflexivity.
 - reflexivity.
Qed.

Theorem ls_derived_reset_persistent st on h : persistent h=true ->
 lsStoreDerived(lsResetScratch st on)h=lsStoreDerived st h.
Proof.
 intro Pers;unfold lsStoreDerived,lsResetScratch;cbn[lsPers lsScr lsScratchOn].
 rewrite Pers;reflexivity.
Qed.

Theorem ls_der_of_view_congr mixHash st st' key :
 (forall c,In c key -> lStoreDerived(lsLevels st')c=lStoreDerived(lsLevels st)c) ->
 lsDerOfView mixHash st' key=lsDerOfView mixHash st key.
Proof.
 induction key as[|u us IH];intro Children;[reflexivity|].
 cbn[lsDerOfView];rewrite(Children u(or_introl eq_refl)).
 rewrite IH;[reflexivity|intros c Child;exact(Children c(or_intror Child))].
Qed.

Theorem ls_find_reset st on key :
 lsStoreFind(lsResetScratch st on)key=lsTableFind(lsPers st)key.
Proof.
 unfold lsStoreFind,lsResetScratch;cbn[lsPers lsScr lsScratchOn].
 change(match lsTableFind(lsPers st)key with
  |Some h=>Some h|None=>if on then lsTableFind lsTablesEmpty key else None end=
  lsTableFind(lsPers st)key).
 destruct(lsTableFind(lsPers st)key);[reflexivity|].
 destruct on;[apply ls_table_find_empty|reflexivity].
Qed.

Theorem ls_reset_wf hashes st on :
 LsWF hashes st -> LsWF hashes(lsResetScratch st on).
Proof.
 intro WF;pose proof(ls_reset_rank st on(ls_wf_rank hashes st WF))as Ranked.
 constructor.
 - destruct(ls_wf_levels hashes st WF)as[rank Levels].
   exists rank;apply l_reset_wf_at;exact Levels.
 - exact(ls_rank_children(lsResetScratch st on)Ranked).
 - intros key h.
   change(lsTableFind(lsPers st)key=Some h <->
    lsStoreView(lsResetScratch st on)h=Some key /\ persistent h=true).
   rewrite(ls_wf_cons_p hashes st WF key h),ls_view_reset.
   destruct(persistent h);[reflexivity|].
   split;intros[View Bad];discriminate.
 - intros key h.
   change(lsTableFind lsTablesEmpty key=Some h <->
    lsStoreView(lsResetScratch st on)h=Some key /\ persistent h=false).
   rewrite ls_table_find_empty,ls_view_reset;split;[discriminate|].
   intros[View Scr];rewrite Scr in View;discriminate.
 - intros key h Hit;change(lsTableFind lsTablesEmpty key=Some h)in Hit.
   rewrite ls_table_find_empty in Hit;discriminate.
 - intros h key View;rewrite ls_view_reset in View.
   destruct(persistent h)eqn:Pers;[|discriminate].
   assert(Children:forall c,In c key ->
    lStoreDerived(lsLevels(lsResetScratch st on))c=lStoreDerived(lsLevels st)c).
   { intros c Child;apply l_derived_reset_persistent.
     destruct(ls_wf_children hashes st WF h key View c Child)as[Live Lifetime].
     exact(Lifetime Pers). }
   rewrite(ls_derived_reset_persistent st on h Pers),
    (ls_der_of_view_congr(nameMixHash hashes)st(lsResetScratch st on)key Children).
   exact(ls_wf_der_exact hashes st WF h key View).
 - exact(ls_wf_sized_p hashes st WF).
 - apply ls_tables_sized_empty.
 - exact(ls_wf_cap_p hashes st WF).
 - intro key;change(Z.of_nat(lsTableSizeOf lsTablesEmpty key)<=lsIndexCap).
   rewrite ls_table_size_empty;unfold lsIndexCap;cbn[Z.of_nat];lia.
 - intro Off;reflexivity.
 - reflexivity.
Qed.

Theorem ls_enable_wf hashes st : LsWF hashes st -> LsWF hashes(lsEnableScratch st).
Proof. exact(ls_reset_wf hashes st true). Qed.
Theorem ls_drop_wf hashes st : LsWF hashes st -> LsWF hashes(lsDropScratch st).
Proof. exact(ls_reset_wf hashes st false). Qed.

Theorem ls_wf_find_view hashes st key h :
 LsWF hashes st -> lsStoreFind st key=Some h -> lsStoreView st h=Some key.
Proof.
 intros WF Hit;unfold lsStoreFind in Hit.
 change(match lsTableFind(lsPers st)key with
  |Some found=>Some found|None=>if lsScratchOn st then lsTableFind(lsScr st)key else None end=Some h)in Hit.
 destruct(lsTableFind(lsPers st)key)as[found|]eqn:Pers.
 - injection Hit as Same;subst found.
   exact(proj1(proj1(ls_wf_cons_p hashes st WF key h)Pers)).
 - destruct(lsScratchOn st);[|discriminate].
   exact(proj1(proj1(ls_wf_cons_s hashes st WF key h)Hit)).
Qed.

Theorem ls_wf_find_iff hashes st key h : LsWF hashes st ->
 (lsStoreFind st key=Some h <-> lsStoreView st h=Some key).
Proof.
 intro WF;split.
 - intro Hit;exact(ls_wf_find_view hashes st key h WF Hit).
 - intro View;destruct(persistent h)eqn:Tier.
   + apply ls_store_find_persistent.
     apply(proj2(ls_wf_cons_p hashes st WF key h));split;assumption.
   + assert(Hit:lsTableFind(lsScr st)key=Some h).
     { apply(proj2(ls_wf_cons_s hashes st WF key h));split;assumption. }
     pose proof(ls_wf_fresh hashes st WF key h Hit)as Miss.
     assert(On:lsScratchOn st=true).
     { destruct(lsScratchOn st)eqn:Mode;[reflexivity|].
       unfold lsStoreView in View;rewrite Tier,Mode in View;discriminate. }
     unfold lsStoreFind;change(match lsTableFind(lsPers st)key with
      |Some found=>Some found|None=>if lsScratchOn st then lsTableFind(lsScr st)key else None end=Some h).
     rewrite Miss,On,Hit;reflexivity.
Qed.

Theorem ls_wf_persistent_hit hashes st key h :
 LsWF hashes st -> lsTableFind(lsPers st)key=Some h ->
 lsStoreView st h=Some key /\ persistent h=true /\
 lsStoreDerived st h=lsDerOfView(nameMixHash hashes)st key.
Proof.
 intros WF Hit;destruct(proj1(ls_wf_cons_p hashes st WF key h)Hit)as[View Pers].
 split;[exact View|split;[exact Pers|exact(ls_wf_der_exact hashes st WF h key View)]].
Qed.

Theorem ls_wf_scratch_hit hashes st key h :
 LsWF hashes st -> lsTableFind(lsScr st)key=Some h ->
 lsStoreView st h=Some key /\ persistent h=false /\ lsTableFind(lsPers st)key=None /\
 lsStoreDerived st h=lsDerOfView(nameMixHash hashes)st key.
Proof.
 intros WF Hit;destruct(proj1(ls_wf_cons_s hashes st WF key h)Hit)as[View Scr].
 split;[exact View|split;[exact Scr|split]].
 - exact(ls_wf_fresh hashes st WF key h Hit).
 - exact(ls_wf_der_exact hashes st WF h key View).
Qed.

Theorem ls_wf_find_metadata hashes st key h :
 LsWF hashes st -> lsStoreFind st key=Some h ->
 lsStoreView st h=Some key /\ lsStoreDerived st h=lsDerOfView(nameMixHash hashes)st key.
Proof.
 intros WF Hit;pose proof(ls_wf_find_view hashes st key h WF Hit)as View.
 split;[exact View|exact(ls_wf_der_exact hashes st WF h key View)].
Qed.

Theorem ls_wf_find_denotation hashes st key h :
 LsWF hashes st -> lsStoreFind st key=Some h -> lsDenote st h=lDenoteList(lsLevels st)key.
Proof.
 intros WF Hit;apply ls_denote_view;exact(ls_wf_find_view hashes st key h WF Hit).
Qed.

Theorem ls_wf_find_denotes hashes st key h :
 LsWF hashes st -> lsStoreFind st key=Some h -> exists values,lsDenote st h=Some values.
Proof.
 intros WF Hit;apply ls_denote_live.
 - exact(ls_wf_rank hashes st WF).
 - exists key;exact(ls_wf_find_view hashes st key h WF Hit).
Qed.

Theorem ls_wf_denote_live hashes st h :
 LsWF hashes st -> LsLive st h -> exists values,lsDenote st h=Some values.
Proof. intros WF Live;exact(ls_denote_live st h(ls_wf_rank hashes st WF)Live). Qed.

Theorem ls_wf_denote_enable_persistent hashes st h :
 LsWF hashes st -> persistent h=true -> lsDenote(lsEnableScratch st)h=lsDenote st h.
Proof.
 intros WF Pers;exact(ls_denote_enable_persistent st h(ls_wf_rank hashes st WF)Pers).
Qed.
Theorem ls_wf_denote_drop_persistent hashes st h :
 LsWF hashes st -> persistent h=true -> lsDenote(lsDropScratch st)h=lsDenote st h.
Proof.
 intros WF Pers;exact(ls_denote_drop_persistent st h(ls_wf_rank hashes st WF)Pers).
Qed.

(** The existing-hit branch needs no spare capacity. Its view and metadata
    correctness are derived from full WF, not assumed for arbitrary cons. *)
Theorem ls_wf_checked_hit hashes st key h :
 LsWF hashes st -> lsStoreFind st key=Some h ->
 lsStoreInternChecked(nameMixHash hashes)st key=Some(h,st) /\
 lsStoreView st h=Some key /\ lsStoreDerived st h=lsDerOfView(nameMixHash hashes)st key /\
 exists values,lsDenote st h=Some values.
Proof.
 intros WF Hit;split.
 - unfold lsStoreInternChecked;rewrite Hit;reflexivity.
 - destruct(ls_wf_find_metadata hashes st key h WF Hit)as[View Metadata].
   split;[exact View|split;[exact Metadata|exact(ls_wf_find_denotes hashes st key h WF Hit)]].
Qed.

End AguaLArenaTypedLsWF.
Print Assumptions AguaLArenaTypedLsWF.ls_wf_rank.
Print Assumptions AguaLArenaTypedLsWF.ls_empty_wf.
Print Assumptions AguaLArenaTypedLsWF.ls_enable_wf.
Print Assumptions AguaLArenaTypedLsWF.ls_drop_wf.
Print Assumptions AguaLArenaTypedLsWF.ls_wf_persistent_hit.
Print Assumptions AguaLArenaTypedLsWF.ls_wf_scratch_hit.
Print Assumptions AguaLArenaTypedLsWF.ls_wf_find_metadata.
Print Assumptions AguaLArenaTypedLsWF.ls_wf_find_denotes.
Print Assumptions AguaLArenaTypedLsWF.ls_wf_denote_drop_persistent.
Print Assumptions AguaLArenaTypedLsWF.ls_wf_checked_hit.
