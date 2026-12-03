(** Concrete structural level ranks and canonical readback fuel.
    LRankAt is the rank fragment of pinned ConRon/Arena/WF.lean:154-180:
    childOK, nchildOK, rankP, rankS, scrOff and sync are the actual typed
    clauses, and ns is projected to the concrete NStoreRanked fragment.
    Children come from lStoreView, including its rejection of wide params.
    Names keep their unbounded natural numeric payloads and actual nested
    scratch flag. No semantic readback or machine-number fitting premise
    appears in the rank invariant.

    This is NOT full LWFAt/LStoreWF: consP/consS, fresh, derExact, table
    sizing/capacity and the remaining nested NStoreWF clauses are separate.
    The supplied-fuel evaluator calls canonical nDenote at every parameter;
    only level recursion consumes level fuel. Arbitrary successful level
    fuel is enlarged to a common bound before comparison with nodeCount+1.

    Scratch reset is the actual nested LStore/NStore value transformation.
    Persistent child lifetime and rankP justify preserved readback even
    though BOTH canonical counts can shrink. These results do not establish
    physical reset execution, interning preservation, or promotion. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection
 AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank AguaLArenaTypedLevelDenotation.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection
 AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank AguaLArenaTypedLevelDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedLevelRank.

Definition lChildren (v:LNodeView) : list(handle LevelKind) := match v with
 | LSuccView u=>[u] | LMaxView u v | LIMaxView u v=>[u;v] | _=>[]
 end.
Definition lNameChildren (v:LNodeView) : list(handle NameKind) := match v with
 | LParamView n=>[n] | _=>[]
 end.
Definition LLive (st:LStore) (h:handle LevelKind) : Prop :=
 exists v,lStoreView st h=Some v.

Record LRankAt (st:LStore) (rank:handle LevelKind->nat) : Prop := MakeLRankAt {
 l_rank_names:NStoreRanked(lNames st);
 l_rank_children:forall h v,lStoreView st h=Some v -> forall c,In c(lChildren v) ->
  LLive st c /\ (rank c<rank h)%nat /\ (persistent h=true -> persistent c=true);
 l_rank_name_children:forall h v,lStoreView st h=Some v -> forall n,In n(lNameChildren v) ->
  NLive(lNames st)n /\ (persistent h=true -> persistent n=true);
 l_rank_persistent:forall h,persistent h=true -> LLive st h ->
  (rank h<lTableCount(lPers st))%nat;
 l_rank_scratch:forall h,persistent h=false -> LLive st h ->
  (rank h<lNodeCount st)%nat;
 l_rank_scratch_off:lScratchOn st=false -> lScr st=lTablesEmpty;
 l_rank_sync:lScratchOn st=nScratchOn(lNames st)
}.
Definition LStoreRanked (st:LStore) : Prop := exists rank,LRankAt st rank.

Theorem l_rank_below_node_count st rank h:
 LRankAt st rank -> LLive st h -> (rank h<lNodeCount st)%nat.
Proof.
 intros Ranked Live;destruct(persistent h)eqn:Tier.
 - pose proof(l_rank_persistent st rank Ranked h Tier Live)as Bound.
   unfold lNodeCount;lia.
 - exact(l_rank_scratch st rank Ranked h Tier Live).
Qed.

(** Absent handles also agree at all positive fuels above their rank. *)
Theorem l_denote_aux_congr st rank:
 LRankAt st rank -> forall bound h fuel fuel',
 (rank h<bound)%nat -> (rank h<fuel)%nat -> (rank h<fuel')%nat ->
 lDenoteAux st fuel h=lDenoteAux st fuel' h.
Proof.
 intro Ranked;induction bound as[|bound IH];intros h fuel fuel' Limit Enough Enough';[lia|].
 destruct fuel as[|fuel];[lia|];destruct fuel' as[|fuel'];[lia|].
 cbn[lDenoteAux];destruct(lStoreView st h)as[v|]eqn:View;
  [destruct v as[|u|u v|u v|n]|];try reflexivity.
 - destruct(l_rank_children st rank Ranked h(LSuccView u)View u(or_introl eq_refl))
    as[Live[Less Lifetime]].
   rewrite(IH u fuel fuel' ltac:(lia)ltac:(lia)ltac:(lia));reflexivity.
 - destruct(l_rank_children st rank Ranked h(LMaxView u v)View u(or_introl eq_refl))
    as[LiveU[LessU LifetimeU]].
   destruct(l_rank_children st rank Ranked h(LMaxView u v)View v(or_intror(or_introl eq_refl)))
    as[LiveV[LessV LifetimeV]].
   rewrite(IH u fuel fuel' ltac:(lia)ltac:(lia)ltac:(lia)),
    (IH v fuel fuel' ltac:(lia)ltac:(lia)ltac:(lia));reflexivity.
 - destruct(l_rank_children st rank Ranked h(LIMaxView u v)View u(or_introl eq_refl))
    as[LiveU[LessU LifetimeU]].
   destruct(l_rank_children st rank Ranked h(LIMaxView u v)View v(or_intror(or_introl eq_refl)))
    as[LiveV[LessV LifetimeV]].
   rewrite(IH u fuel fuel' ltac:(lia)ltac:(lia)ltac:(lia)),
    (IH v fuel fuel' ltac:(lia)ltac:(lia)ltac:(lia));reflexivity.
Qed.

Theorem l_denote_aux_rank_canonical st rank h fuel:
 LRankAt st rank -> LLive st h -> (rank h<fuel)%nat ->
 lDenoteAux st fuel h=lDenote st h.
Proof.
 intros Ranked Live Enough;unfold lDenote.
 apply(l_denote_aux_congr st rank Ranked(Datatypes.S(rank h))h fuel(Datatypes.S(lNodeCount st)));
  try lia.
 pose proof(l_rank_below_node_count st rank h Ranked Live);lia.
Qed.

Theorem l_denote_aux_live_at_rank st rank:
 LRankAt st rank -> forall bound h fuel,
 (rank h<bound)%nat -> (rank h<fuel)%nat -> LLive st h ->
 exists level,lDenoteAux st fuel h=Some level.
Proof.
 intro Ranked;induction bound as[|bound IH];intros h fuel Limit Enough Live;[lia|].
 destruct fuel as[|fuel];[lia|].
 destruct Live as[v View];cbn[lDenoteAux];rewrite View;destruct v as[|u|u v|u v|n].
 - exists Syntax.LZero;reflexivity.
 - destruct(l_rank_children st rank Ranked h(LSuccView u)View u(or_introl eq_refl))
    as[Child[Less Lifetime]].
   destruct(IH u fuel ltac:(lia)ltac:(lia)Child)as[level Read].
   rewrite Read;exists(Syntax.LSucc level);reflexivity.
 - destruct(l_rank_children st rank Ranked h(LMaxView u v)View u(or_introl eq_refl))
    as[LiveU[LessU LifetimeU]].
   destruct(l_rank_children st rank Ranked h(LMaxView u v)View v(or_intror(or_introl eq_refl)))
    as[LiveV[LessV LifetimeV]].
   destruct(IH u fuel ltac:(lia)ltac:(lia)LiveU)as[left ReadU].
   destruct(IH v fuel ltac:(lia)ltac:(lia)LiveV)as[right ReadV].
   rewrite ReadU,ReadV;exists(Syntax.LMax left right);reflexivity.
 - destruct(l_rank_children st rank Ranked h(LIMaxView u v)View u(or_introl eq_refl))
    as[LiveU[LessU LifetimeU]].
   destruct(l_rank_children st rank Ranked h(LIMaxView u v)View v(or_intror(or_introl eq_refl)))
    as[LiveV[LessV LifetimeV]].
   destruct(IH u fuel ltac:(lia)ltac:(lia)LiveU)as[left ReadU].
   destruct(IH v fuel ltac:(lia)ltac:(lia)LiveV)as[right ReadV].
   rewrite ReadU,ReadV;exists(Syntax.LIMax left right);reflexivity.
 - destruct(l_rank_names st rank Ranked)as[nameRank Names].
   destruct(l_rank_name_children st rank Ranked h(LParamView n)View n(or_introl eq_refl))
    as[NameLive Lifetime].
   destruct(n_denote_live(lNames st)nameRank n Names NameLive)as[name Read].
   rewrite Read;exists(Syntax.LParam name);reflexivity.
Qed.

Theorem l_denote_live st rank h:
 LRankAt st rank -> LLive st h -> exists level,lDenote st h=Some level.
Proof.
 intros Ranked Live;unfold lDenote.
 apply(l_denote_aux_live_at_rank st rank Ranked(Datatypes.S(rank h))h(Datatypes.S(lNodeCount st)));
  [lia|pose proof(l_rank_below_node_count st rank h Ranked Live);lia|exact Live].
Qed.

Theorem l_denote_aux_success_live st fuel h level:
 lDenoteAux st fuel h=Some level -> LLive st h.
Proof.
 destruct fuel as[|fuel];[discriminate|].
 cbn[lDenoteAux];destruct(lStoreView st h)as[v|]eqn:View;[|discriminate].
 intro Read;exists v;exact View.
Qed.

Theorem l_denote_live_iff st rank h:
 LRankAt st rank -> ((exists level,lDenote st h=Some level) <-> LLive st h).
Proof.
 intro Ranked;split.
 - intros[level Read];exact(l_denote_aux_success_live st(Datatypes.S(lNodeCount st))h level Read).
 - apply l_denote_live with(rank:=rank);exact Ranked.
Qed.

Definition lDenoteView (st:LStore) (v:LNodeView) : option Syntax.Level := match v with
 | LZeroView=>Some Syntax.LZero
 | LSuccView u=>option_map Syntax.LSucc(lDenote st u)
 | LMaxView u v=>match lDenote st u,lDenote st v with
   | Some a,Some b=>Some(Syntax.LMax a b) | _,_=>None end
 | LIMaxView u v=>match lDenote st u,lDenote st v with
   | Some a,Some b=>Some(Syntax.LIMax a b) | _,_=>None end
 | LParamView n=>option_map Syntax.LParam(nDenote(lNames st)n)
 end.

Theorem l_denote_unfold st rank h v:
 LRankAt st rank -> lStoreView st h=Some v -> lDenote st h=lDenoteView st v.
Proof.
 intros Ranked View;unfold lDenote at 1;cbn[lDenoteAux];rewrite View.
 destruct v as[|u|u v|u v|n];cbn[lDenoteView];try reflexivity.
 - destruct(l_rank_children st rank Ranked h(LSuccView u)View u(or_introl eq_refl))
    as[Live[Less Lifetime]].
   rewrite(l_denote_aux_rank_canonical st rank u(lNodeCount st)Ranked Live
    (l_rank_below_node_count st rank u Ranked Live));reflexivity.
 - destruct(l_rank_children st rank Ranked h(LMaxView u v)View u(or_introl eq_refl))
    as[LiveU[LessU LifetimeU]].
   destruct(l_rank_children st rank Ranked h(LMaxView u v)View v(or_intror(or_introl eq_refl)))
    as[LiveV[LessV LifetimeV]].
   rewrite(l_denote_aux_rank_canonical st rank u(lNodeCount st)Ranked LiveU
    (l_rank_below_node_count st rank u Ranked LiveU)),
    (l_denote_aux_rank_canonical st rank v(lNodeCount st)Ranked LiveV
    (l_rank_below_node_count st rank v Ranked LiveV));reflexivity.
 - destruct(l_rank_children st rank Ranked h(LIMaxView u v)View u(or_introl eq_refl))
    as[LiveU[LessU LifetimeU]].
   destruct(l_rank_children st rank Ranked h(LIMaxView u v)View v(or_intror(or_introl eq_refl)))
    as[LiveV[LessV LifetimeV]].
   rewrite(l_denote_aux_rank_canonical st rank u(lNodeCount st)Ranked LiveU
    (l_rank_below_node_count st rank u Ranked LiveU)),
    (l_denote_aux_rank_canonical st rank v(lNodeCount st)Ranked LiveV
    (l_rank_below_node_count st rank v Ranked LiveV));reflexivity.
Qed.

(** Only increases fuel; no rank hypothesis is needed. *)
Theorem l_denote_aux_mono st fuel:
 forall later h level,(fuel<=later)%nat ->
 lDenoteAux st fuel h=Some level -> lDenoteAux st later h=Some level.
Proof.
 induction fuel as[|fuel IH];intros later h level Bound Read;[discriminate|].
 destruct later as[|later];[lia|];cbn[lDenoteAux]in *.
 destruct(lStoreView st h)as[v|]eqn:View;[destruct v as[|u|u v|u v|n]|];try exact Read.
 - destruct(lDenoteAux st fuel u)as[child|]eqn:Child;[|discriminate].
   rewrite(IH later u child ltac:(lia)Child);exact Read.
 - destruct(lDenoteAux st fuel u)as[left|]eqn:Left;[|discriminate].
   destruct(lDenoteAux st fuel v)as[right|]eqn:Right;[|discriminate].
   rewrite(IH later u left ltac:(lia)Left),(IH later v right ltac:(lia)Right);exact Read.
 - destruct(lDenoteAux st fuel u)as[left|]eqn:Left;[|discriminate].
   destruct(lDenoteAux st fuel v)as[right|]eqn:Right;[|discriminate].
   rewrite(IH later u left ltac:(lia)Left),(IH later v right ltac:(lia)Right);exact Read.
Qed.

Theorem l_denote_aux_success_canonical st rank fuel h level:
 LRankAt st rank -> lDenoteAux st fuel h=Some level -> lDenote st h=Some level.
Proof.
 intros Ranked Read;pose proof(l_denote_aux_success_live st fuel h level Read)as Live.
 set(later:=Nat.max fuel(Datatypes.S(lNodeCount st))).
 assert(LeFuel:(fuel<=later)%nat)by(apply Nat.le_max_l).
 assert(LeCount:(Datatypes.S(lNodeCount st)<=later)%nat)by(apply Nat.le_max_r).
 pose proof(l_denote_aux_mono st fuel later h level LeFuel Read)as Later.
 assert(Enough:(rank h<later)%nat).
 { pose proof(l_rank_below_node_count st rank h Ranked Live);lia. }
 rewrite(l_denote_aux_rank_canonical st rank h later Ranked Live Enough)in Later;exact Later.
Qed.

Theorem l_denote_some_iff_fuel st rank h level:
 LRankAt st rank -> (lDenote st h=Some level <-> exists fuel,lDenoteAux st fuel h=Some level).
Proof.
 intro Ranked;split.
 - intro Read;exists(Datatypes.S(lNodeCount st));exact Read.
 - intros[fuel Read];exact(l_denote_aux_success_canonical st rank fuel h level Ranked Read).
Qed.

(** This resets the real nested name store as well as the level scratch
    tables. on=true/false are definitionally enableScratch/dropScratch. *)
Definition lResetScratch (st:LStore) (on:bool) : LStore :=
 MakeLStore(nResetScratch(lNames st)on)(lPers st)lTablesEmpty on.

Lemma l_empty_table_view h : lTableGet lTablesEmpty h=None.
Proof.
 unfold lTableGet;cbn[lTablesEmpty lZeros lSuccs lMaxs lIMaxs lParams empty nodes].
 rewrite !nth_error_nil;repeat destruct(tag h=?_);try reflexivity.
 destruct(isWide h);reflexivity.
Qed.

Theorem l_view_reset st on h:
 lStoreView(lResetScratch st on)h=if persistent h then lStoreView st h else None.
Proof.
 unfold lStoreView,lResetScratch;cbn[lPers lScr lScratchOn].
 destruct(persistent h);[reflexivity|destruct on;[apply l_empty_table_view|reflexivity]].
Qed.

Theorem l_live_reset st on h:
 LLive st h -> persistent h=true -> LLive(lResetScratch st on)h.
Proof. intros[v View]Pers;exists v;rewrite l_view_reset,Pers;exact View. Qed.

Theorem l_empty_store_view h : lStoreView lStoreEmpty h=None.
Proof.
 unfold lStoreView,lStoreEmpty;cbn[lPers lScr lScratchOn].
 destruct(persistent h);[apply l_empty_table_view|reflexivity].
Qed.

Theorem l_empty_rank : LRankAt lStoreEmpty(fun _=>0%nat).
Proof.
 constructor.
 - exists(fun _=>0%nat);apply n_empty_rank.
 - intros h v View;rewrite l_empty_store_view in View;discriminate.
 - intros h v View;rewrite l_empty_store_view in View;discriminate.
 - intros h Pers[v View];rewrite l_empty_store_view in View;discriminate.
 - intros h Scr[v View];rewrite l_empty_store_view in View;discriminate.
 - intro Off;reflexivity.
 - reflexivity.
Qed.

Theorem l_reset_count st on:
 lNodeCount(lResetScratch st on)=lTableCount(lPers st).
Proof.
 unfold lNodeCount.
 change ((lTableCount(lPers st)+0)%nat=lTableCount(lPers st)).
 apply Nat.add_0_r.
Qed.

Theorem l_reset_rank st rank on:
 LRankAt st rank -> LRankAt(lResetScratch st on)rank.
Proof.
 intro Ranked;constructor.
 - destruct(l_rank_names st rank Ranked)as[nameRank Names].
   exists nameRank;apply n_reset_rank;exact Names.
 - intros h v View c Child;rewrite l_view_reset in View.
   destruct(persistent h)eqn:Pers;[|discriminate].
   destruct(l_rank_children st rank Ranked h v View c Child)as[Live[Less Lifetime]].
   split;[exact(l_live_reset st on c Live(Lifetime Pers))|split;[exact Less|intros _;exact(Lifetime Pers)]].
 - intros h v View n Child;rewrite l_view_reset in View.
   destruct(persistent h)eqn:Pers;[|discriminate].
   destruct(l_rank_name_children st rank Ranked h v View n Child)as[Live Lifetime].
   split;[exact(n_live_reset(lNames st)on n Live(Lifetime Pers))|intros _;exact(Lifetime Pers)].
 - intros h Pers[v View];rewrite l_view_reset,Pers in View.
   exact(l_rank_persistent st rank Ranked h Pers(ex_intro _ v View)).
 - intros h Scr[v View];rewrite l_view_reset,Scr in View;discriminate.
 - intro Off;reflexivity.
 - reflexivity.
Qed.

Theorem l_enable_rank st rank:
 LRankAt st rank -> LRankAt(lEnableScratch st)rank.
Proof. exact(l_reset_rank st rank true). Qed.

Theorem l_drop_rank st rank:
 LRankAt st rank -> LRankAt(lDropScratch st)rank.
Proof. exact(l_reset_rank st rank false). Qed.

Theorem l_denote_aux_reset_persistent st rank on fuel h:
 LRankAt st rank -> persistent h=true ->
 lDenoteAux(lResetScratch st on)fuel h=lDenoteAux st fuel h.
Proof.
 intro Ranked;revert h;induction fuel as[|fuel IH];intros h Pers;[reflexivity|].
 cbn[lDenoteAux];rewrite l_view_reset,Pers.
 destruct(lStoreView st h)as[v|]eqn:View;[destruct v as[|u|u v|u v|n]|];try reflexivity.
 - destruct(l_rank_children st rank Ranked h(LSuccView u)View u(or_introl eq_refl))
    as[Live[Less Lifetime]].
   rewrite(IH u(Lifetime Pers));reflexivity.
 - destruct(l_rank_children st rank Ranked h(LMaxView u v)View u(or_introl eq_refl))
    as[LiveU[LessU LifetimeU]].
   destruct(l_rank_children st rank Ranked h(LMaxView u v)View v(or_intror(or_introl eq_refl)))
    as[LiveV[LessV LifetimeV]].
   rewrite(IH u(LifetimeU Pers)),(IH v(LifetimeV Pers));reflexivity.
 - destruct(l_rank_children st rank Ranked h(LIMaxView u v)View u(or_introl eq_refl))
    as[LiveU[LessU LifetimeU]].
   destruct(l_rank_children st rank Ranked h(LIMaxView u v)View v(or_intror(or_introl eq_refl)))
    as[LiveV[LessV LifetimeV]].
   rewrite(IH u(LifetimeU Pers)),(IH v(LifetimeV Pers));reflexivity.
 - destruct(l_rank_names st rank Ranked)as[nameRank Names].
   destruct(l_rank_name_children st rank Ranked h(LParamView n)View n(or_introl eq_refl))
    as[NameLive Lifetime].
   change(option_map Syntax.LParam(nDenote(nResetScratch(lNames st)on)n)=
    option_map Syntax.LParam(nDenote(lNames st)n)).
   rewrite(n_denote_reset_persistent(lNames st)nameRank on n Names(Lifetime Pers));reflexivity.
Qed.

(** rankP bounds the new level count; nested name rankP was used above
    for parameters. Neither canonical fuel is assumed unchanged. *)
Theorem l_denote_reset_persistent st rank on h:
 LRankAt st rank -> persistent h=true -> lDenote(lResetScratch st on)h=lDenote st h.
Proof.
 intros Ranked Pers;unfold lDenote at 1.
 rewrite(l_denote_aux_reset_persistent st rank on(Datatypes.S(lNodeCount(lResetScratch st on)))h Ranked Pers).
 destruct(lStoreView st h)as[v|]eqn:View.
 - apply(l_denote_aux_rank_canonical st rank h(Datatypes.S(lNodeCount(lResetScratch st on)))Ranked).
   + exists v;exact View.
   + rewrite l_reset_count.
     pose proof(l_rank_persistent st rank Ranked h Pers(ex_intro _ v View));lia.
 - unfold lDenote;cbn[lDenoteAux];rewrite View;reflexivity.
Qed.

Theorem l_denote_enable_persistent st rank h:
 LRankAt st rank -> persistent h=true -> lDenote(lEnableScratch st)h=lDenote st h.
Proof. exact(l_denote_reset_persistent st rank true h). Qed.

Theorem l_denote_drop_persistent st rank h:
 LRankAt st rank -> persistent h=true -> lDenote(lDropScratch st)h=lDenote st h.
Proof. exact(l_denote_reset_persistent st rank false h). Qed.

End AguaLArenaTypedLevelRank.
Print Assumptions AguaLArenaTypedLevelRank.l_rank_below_node_count.
Print Assumptions AguaLArenaTypedLevelRank.l_denote_aux_congr.
Print Assumptions AguaLArenaTypedLevelRank.l_denote_live.
Print Assumptions AguaLArenaTypedLevelRank.l_denote_unfold.
Print Assumptions AguaLArenaTypedLevelRank.l_denote_aux_success_canonical.
Print Assumptions AguaLArenaTypedLevelRank.l_empty_rank.
Print Assumptions AguaLArenaTypedLevelRank.l_reset_rank.
Print Assumptions AguaLArenaTypedLevelRank.l_denote_drop_persistent.
