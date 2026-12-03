(** The concrete liveness/lifetime fragment of pinned ConRon/Arena/WF.lean
    LsWF (lines 190-211). A stored list has level children but no LsIdx
    children, so there is no list rank and no list fuel. Its nested LStore
    uses LStoreRanked, including the real nested NStore rank fragment.

    LsRankInvariant retains lchildOK, scrOff and sync, and projects ls to
    that nested rank fragment. It is not full LsWF/LsStoreWF: consP/consS,
    fresh, derExact, sizing/capacity and the omitted nested WF clauses still
    need separate proofs. Neither metadata nor successful semantic readback
    is an invariant premise. Raw numeric name components remain nat.

    Reset is the actual LsStore/LStore/NStore nested transformation. The
    persistent-child lifetime clause proves preserved canonical list
    readback when the nested level and name counts both shrink. No physical
    reset, interning invariant preservation, or promotion is asserted. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaUniverseListKeys AguaLArenaUniverseListTables
 AguaLArenaTypedNameLevelStore AguaLArenaTypedLsStore
 AguaLArenaTypedLevelDenotation AguaLArenaTypedLevelRank AguaLArenaTypedLsDenotation.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaUniverseListKeys AguaLArenaUniverseListTables
 AguaLArenaTypedNameLevelStore AguaLArenaTypedLsStore
 AguaLArenaTypedLevelDenotation AguaLArenaTypedLevelRank AguaLArenaTypedLsDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedLsRank.

Definition LsLive (st:LsStore) (h:handle LevelsKind) : Prop :=
 exists us,lsStoreView st h=Some us.

Record LsRankInvariant (st:LsStore) : Prop := MakeLsRankInvariant {
 ls_rank_levels:LStoreRanked(lsLevels st);
 ls_rank_children:forall h us,lsStoreView st h=Some us -> forall c,In c us ->
  LLive(lsLevels st)c /\ (persistent h=true -> persistent c=true);
 ls_rank_scratch_off:lsScratchOn st=false -> lsScr st=lsTablesEmpty;
 ls_rank_sync:lsScratchOn st=lScratchOn(lsLevels st)
}.

(** A finite list folds canonical level readback; no list-fuel parameter. *)
Theorem l_denote_list_live st rank us:
 LRankAt st rank -> Forall(LLive st)us ->
 exists values,lDenoteList st us=Some values.
Proof.
 intros Ranked Live;induction Live as[|u us Head Tail IH].
 - exists[];reflexivity.
 - destruct(l_denote_live st rank u Ranked Head)as[level Read].
   destruct IH as[levels Reads];cbn[lDenoteList];rewrite Read,Reads.
   exists(level::levels);reflexivity.
Qed.

Theorem ls_view_children_live st h us:
 LsRankInvariant st -> lsStoreView st h=Some us -> Forall(LLive(lsLevels st))us.
Proof.
 intros Ranked View;apply Forall_forall;intros c Child.
 exact(proj1(ls_rank_children st Ranked h us View c Child)).
Qed.

Theorem ls_denote_live st h:
 LsRankInvariant st -> LsLive st h -> exists values,lsDenote st h=Some values.
Proof.
 intros Ranked[us View];destruct(ls_rank_levels st Ranked)as[rank Levels].
 destruct(l_denote_list_live(lsLevels st)rank us Levels
  (ls_view_children_live st h us Ranked View))as[values Read].
 exists values;unfold lsDenote;rewrite View;exact Read.
Qed.

Theorem ls_denote_success_live st h values:
 lsDenote st h=Some values -> LsLive st h.
Proof.
 unfold lsDenote;destruct(lsStoreView st h)as[us|]eqn:View;[|discriminate].
 intro Read;exists us;exact View.
Qed.

Theorem ls_denote_live_iff st h:
 LsRankInvariant st -> ((exists values,lsDenote st h=Some values) <-> LsLive st h).
Proof.
 intro Ranked;split.
 - intros[values Read];exact(ls_denote_success_live st h values Read).
 - apply ls_denote_live;exact Ranked.
Qed.

Definition lsResetScratch (st:LsStore) (on:bool) : LsStore :=
 MakeLsStore(lResetScratch(lsLevels st)on)(lsPers st)lsTablesEmpty on.

Lemma ls_empty_table_view h : lsTableGet lsTablesEmpty h=None.
Proof.
 unfold lsTableGet;cbn[lsTablesEmpty empty nodes].
 rewrite nth_error_nil;destruct(tag h=?0);reflexivity.
Qed.

Theorem ls_view_reset st on h:
 lsStoreView(lsResetScratch st on)h=if persistent h then lsStoreView st h else None.
Proof.
 unfold lsStoreView,lsResetScratch;cbn[lsPers lsScr lsScratchOn].
 destruct(persistent h);[reflexivity|destruct on;[apply ls_empty_table_view|reflexivity]].
Qed.

Theorem ls_live_reset st on h:
 LsLive st h -> persistent h=true -> LsLive(lsResetScratch st on)h.
Proof. intros[us View]Pers;exists us;rewrite ls_view_reset,Pers;exact View. Qed.

Theorem ls_empty_store_view h : lsStoreView lsStoreEmpty h=None.
Proof.
 unfold lsStoreView,lsStoreEmpty;cbn[lsPers lsScr lsScratchOn].
 destruct(persistent h);[apply ls_empty_table_view|reflexivity].
Qed.

Theorem ls_empty_rank : LsRankInvariant lsStoreEmpty.
Proof.
 constructor.
 - exists(fun _=>0%nat);apply l_empty_rank.
 - intros h us View;rewrite ls_empty_store_view in View;discriminate.
 - intro Off;reflexivity.
 - reflexivity.
Qed.

Theorem ls_reset_rank st on:
 LsRankInvariant st -> LsRankInvariant(lsResetScratch st on).
Proof.
 intro Ranked;constructor.
 - destruct(ls_rank_levels st Ranked)as[rank Levels].
   exists rank;apply l_reset_rank;exact Levels.
 - intros h us View c Child;rewrite ls_view_reset in View.
   destruct(persistent h)eqn:Pers;[|discriminate].
   destruct(ls_rank_children st Ranked h us View c Child)as[Live Lifetime].
   split;[exact(l_live_reset(lsLevels st)on c Live(Lifetime Pers))|intros _;exact(Lifetime Pers)].
 - intro Off;reflexivity.
 - reflexivity.
Qed.

Theorem ls_enable_rank st:
 LsRankInvariant st -> LsRankInvariant(lsEnableScratch st).
Proof. exact(ls_reset_rank st true). Qed.

Theorem ls_drop_rank st:
 LsRankInvariant st -> LsRankInvariant(lsDropScratch st).
Proof. exact(ls_reset_rank st false). Qed.

Theorem l_denote_list_reset_persistent st rank on us:
 LRankAt st rank -> Forall(fun h=>persistent h=true)us ->
 lDenoteList(lResetScratch st on)us=lDenoteList st us.
Proof.
 intros Ranked Persistent;induction Persistent as[|h us Pers Tail IH];[reflexivity|].
 cbn[lDenoteList];rewrite(l_denote_reset_persistent st rank on h Ranked Pers),IH;reflexivity.
Qed.

Theorem ls_denote_reset_persistent st on h:
 LsRankInvariant st -> persistent h=true ->
 lsDenote(lsResetScratch st on)h=lsDenote st h.
Proof.
 intros Ranked Pers;unfold lsDenote;rewrite ls_view_reset,Pers.
 destruct(lsStoreView st h)as[us|]eqn:View;[|reflexivity].
 destruct(ls_rank_levels st Ranked)as[rank Levels].
 change(lDenoteList(lResetScratch(lsLevels st)on)us=lDenoteList(lsLevels st)us).
 apply(l_denote_list_reset_persistent(lsLevels st)rank on us Levels).
 apply Forall_forall;intros c Child.
 exact(proj2(ls_rank_children st Ranked h us View c Child)Pers).
Qed.

Theorem ls_denote_enable_persistent st h:
 LsRankInvariant st -> persistent h=true -> lsDenote(lsEnableScratch st)h=lsDenote st h.
Proof. exact(ls_denote_reset_persistent st true h). Qed.

Theorem ls_denote_drop_persistent st h:
 LsRankInvariant st -> persistent h=true -> lsDenote(lsDropScratch st)h=lsDenote st h.
Proof. exact(ls_denote_reset_persistent st false h). Qed.

End AguaLArenaTypedLsRank.
Print Assumptions AguaLArenaTypedLsRank.l_denote_list_live.
Print Assumptions AguaLArenaTypedLsRank.ls_denote_live.
Print Assumptions AguaLArenaTypedLsRank.ls_denote_live_iff.
Print Assumptions AguaLArenaTypedLsRank.ls_empty_rank.
Print Assumptions AguaLArenaTypedLsRank.ls_reset_rank.
Print Assumptions AguaLArenaTypedLsRank.ls_denote_drop_persistent.
