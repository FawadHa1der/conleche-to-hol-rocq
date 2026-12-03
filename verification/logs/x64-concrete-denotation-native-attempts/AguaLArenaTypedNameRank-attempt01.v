(** Concrete structural name ranks and canonical readback fuel.
    NRankAt ports the childOK, rankP, rankS and scrOff clauses of pinned
    ConRon/Arena/WF.lean:124-141. Child edges are the actual typed parent
    handles returned by nStoreView; numeric components remain unbounded nat.
    The scratch flag is the actual NStore flag, not an outer store's flag.

    This is explicitly a rank fragment, not full NWFAt/NStoreWF. The other
    source clauses are consP/consS (lookup iff live view in the selected tier),
    fresh (scratch lookup excludes a persistent hit), derExact (actual name
    hash recurrence), sizedP/sizedS, and capP/capS. They are needed for the
    complete interning/canonicity/WF theorem, but not for the rank-based fuel
    argument in WFProofs.lean:135-188. No semantic readback is a rank premise.

    Arbitrary successful fuel is transferred to canonical nodeCount+1 by
    monotonicity to a common larger fuel and rank-based equality there.
    It is never silently shortened. Scratch reset preserves this fragment;
    rankP supplies the smaller count bound after scratch rows are discarded.
    These are store-value proofs, not physical reset or promotion execution. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection
 AguaLArenaTypedNameDenotation AguaLArenaNameStores AguaLArenaNameMemorySyntax.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection
 AguaLArenaTypedNameDenotation AguaLArenaNameStores AguaLArenaNameMemorySyntax.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedNameRank.

Definition nChildren (v:NNodeView) : list(handle NameKind) := match v with
 | NAnonymous=>[] | NString p _ | NNumber p _=>[p]
 end.
Definition NLive (st:NStore) (h:handle NameKind) : Prop :=
 exists v,nStoreView st h=Some v.

Record NRankAt (st:NStore) (rank:handle NameKind->nat) : Prop := MakeNRankAt {
 n_rank_children:forall h v,nStoreView st h=Some v -> forall c,In c(nChildren v) ->
  NLive st c /\ (rank c<rank h)%nat /\ (persistent h=true -> persistent c=true);
 n_rank_persistent:forall h,persistent h=true -> NLive st h ->
  (rank h<nTableCount(nPers st))%nat;
 n_rank_scratch:forall h,persistent h=false -> NLive st h ->
  (rank h<nNodeCount st)%nat;
 n_rank_scratch_off:nScratchOn st=false -> nScr st=nTablesEmpty
}.
Definition NStoreRanked (st:NStore) : Prop := exists rank,NRankAt st rank.

Theorem n_rank_below_node_count st rank h:
 NRankAt st rank -> NLive st h -> (rank h<nNodeCount st)%nat.
Proof.
 intros Ranked Live;destruct(persistent h)eqn:Tier.
 - pose proof(n_rank_persistent st rank Ranked h Tier Live)as Bound.
   unfold nNodeCount;lia.
 - exact(n_rank_scratch st rank Ranked h Tier Live).
Qed.

(** As in denoteNAux_congr, no liveness premise is needed here: absent
    handles return None at every positive fuel. *)
Theorem n_denote_aux_congr st rank:
 NRankAt st rank -> forall bound h fuel fuel',
 (rank h<bound)%nat -> (rank h<fuel)%nat -> (rank h<fuel')%nat ->
 nDenoteAux st fuel h=nDenoteAux st fuel' h.
Proof.
 intro Ranked;induction bound as[|bound IH];intros h fuel fuel' Limit Enough Enough';[lia|].
 destruct fuel as[|fuel];[lia|];destruct fuel' as[|fuel'];[lia|].
 cbn[nDenoteAux];destruct(nStoreView st h)as[v|]eqn:View;[destruct v as[|p bytes|p number]|];try reflexivity.
 - destruct(n_rank_children st rank Ranked h(NString p bytes)View p(or_introl eq_refl))
    as[Live[Less Lifetime]].
   rewrite(IH p fuel fuel' ltac:(lia)ltac:(lia)ltac:(lia));reflexivity.
 - destruct(n_rank_children st rank Ranked h(NNumber p number)View p(or_introl eq_refl))
    as[Live[Less Lifetime]].
   rewrite(IH p fuel fuel' ltac:(lia)ltac:(lia)ltac:(lia));reflexivity.
Qed.

Theorem n_denote_aux_rank_canonical st rank h fuel:
 NRankAt st rank -> NLive st h -> (rank h<fuel)%nat ->
 nDenoteAux st fuel h=nDenote st h.
Proof.
 intros Ranked Live Enough;unfold nDenote.
 apply(n_denote_aux_congr st rank Ranked(Datatypes.S(rank h))h fuel(Datatypes.S(nNodeCount st)));
  try lia.
 pose proof(n_rank_below_node_count st rank h Ranked Live);lia.
Qed.

Theorem n_denote_aux_live_at_rank st rank:
 NRankAt st rank -> forall bound h fuel,
 (rank h<bound)%nat -> (rank h<fuel)%nat -> NLive st h ->
 exists name,nDenoteAux st fuel h=Some name.
Proof.
 intro Ranked;induction bound as[|bound IH];intros h fuel Limit Enough Live;[lia|].
 destruct fuel as[|fuel];[lia|].
 destruct Live as[v View];cbn[nDenoteAux];rewrite View;destruct v as[|p bytes|p number].
 - exists Syntax.NAnon;reflexivity.
 - destruct(n_rank_children st rank Ranked h(NString p bytes)View p(or_introl eq_refl))
    as[Parent[Less Lifetime]].
   destruct(IH p fuel ltac:(lia)ltac:(lia)Parent)as[name Read].
   rewrite Read;exists(Syntax.NStr name bytes);reflexivity.
 - destruct(n_rank_children st rank Ranked h(NNumber p number)View p(or_introl eq_refl))
    as[Parent[Less Lifetime]].
   destruct(IH p fuel ltac:(lia)ltac:(lia)Parent)as[name Read].
   rewrite Read;exists(Syntax.NNum name number);reflexivity.
Qed.

Theorem n_denote_live st rank h:
 NRankAt st rank -> NLive st h -> exists name,nDenote st h=Some name.
Proof.
 intros Ranked Live;unfold nDenote.
 apply(n_denote_aux_live_at_rank st rank Ranked(Datatypes.S(rank h))h(Datatypes.S(nNodeCount st)));
  [lia|pose proof(n_rank_below_node_count st rank h Ranked Live);lia|exact Live].
Qed.

Theorem n_denote_aux_success_live st fuel h name:
 nDenoteAux st fuel h=Some name -> NLive st h.
Proof.
 destruct fuel as[|fuel];[discriminate|].
 cbn[nDenoteAux];destruct(nStoreView st h)as[v|]eqn:View;[|discriminate].
 intro Read;exists v;exact View.
Qed.

Theorem n_denote_live_iff st rank h:
 NRankAt st rank -> ((exists name,nDenote st h=Some name) <-> NLive st h).
Proof.
 intro Ranked;split.
 - intros[name Read];exact(n_denote_aux_success_live st(Datatypes.S(nNodeCount st))h name Read).
 - apply n_denote_live with(rank:=rank);exact Ranked.
Qed.

Definition nDenoteView (st:NStore) (v:NNodeView) : option Syntax.Name := match v with
 | NAnonymous=>Some Syntax.NAnon
 | NString p bytes=>option_map(fun q=>Syntax.NStr q bytes)(nDenote st p)
 | NNumber p number=>option_map(fun q=>Syntax.NNum q number)(nDenote st p)
 end.

Theorem n_denote_unfold st rank h v:
 NRankAt st rank -> nStoreView st h=Some v -> nDenote st h=nDenoteView st v.
Proof.
 intros Ranked View;unfold nDenote at 1;cbn[nDenoteAux];rewrite View.
 destruct v as[|p bytes|p number];cbn[nDenoteView];[reflexivity| |].
 - destruct(n_rank_children st rank Ranked h(NString p bytes)View p(or_introl eq_refl))
    as[Live[Less Lifetime]].
   rewrite(n_denote_aux_rank_canonical st rank p(nNodeCount st)Ranked Live
    (n_rank_below_node_count st rank p Ranked Live));reflexivity.
 - destruct(n_rank_children st rank Ranked h(NNumber p number)View p(or_introl eq_refl))
    as[Live[Less Lifetime]].
   rewrite(n_denote_aux_rank_canonical st rank p(nNodeCount st)Ranked Live
    (n_rank_below_node_count st rank p Ranked Live));reflexivity.
Qed.

(** Monotonicity holds independently of ranks. It is used only to enlarge
    successful fuel, before the rank theorem compares the enlarged fuel to
    the canonical count. *)
Theorem n_denote_aux_mono st fuel:
 forall later h name,(fuel<=later)%nat ->
 nDenoteAux st fuel h=Some name -> nDenoteAux st later h=Some name.
Proof.
 induction fuel as[|fuel IH];intros later h name Bound Read;[discriminate|].
 destruct later as[|later];[lia|];cbn[nDenoteAux]in *.
 destruct(nStoreView st h)as[v|]eqn:View;[destruct v as[|p bytes|p number]|];try exact Read.
 - destruct(nDenoteAux st fuel p)as[parent|]eqn:Parent;[|discriminate].
   rewrite(IH later p parent ltac:(lia)Parent);exact Read.
 - destruct(nDenoteAux st fuel p)as[parent|]eqn:Parent;[|discriminate].
   rewrite(IH later p parent ltac:(lia)Parent);exact Read.
Qed.

Theorem n_denote_aux_success_canonical st rank fuel h name:
 NRankAt st rank -> nDenoteAux st fuel h=Some name -> nDenote st h=Some name.
Proof.
 intros Ranked Read;pose proof(n_denote_aux_success_live st fuel h name Read)as Live.
 set(later:=Nat.max fuel(Datatypes.S(nNodeCount st))).
 assert(LeFuel:(fuel<=later)%nat)by(apply Nat.le_max_l).
 assert(LeCount:(Datatypes.S(nNodeCount st)<=later)%nat)by(apply Nat.le_max_r).
 pose proof(n_denote_aux_mono st fuel later h name LeFuel Read)as Later.
 assert(Enough:(rank h<later)%nat).
 { pose proof(n_rank_below_node_count st rank h Ranked Live);lia. }
 rewrite(n_denote_aux_rank_canonical st rank h later Ranked Live Enough)in Later;exact Later.
Qed.

Theorem n_denote_some_iff_fuel st rank h name:
 NRankAt st rank -> (nDenote st h=Some name <-> exists fuel,nDenoteAux st fuel h=Some name).
Proof.
 intro Ranked;split.
 - intro Read;exists(Datatypes.S(nNodeCount st));exact Read.
 - intros[fuel Read];exact(n_denote_aux_success_canonical st rank fuel h name Ranked Read).
Qed.

(** Numeric representability is required only when passing through the
    physical word projection. The rank and concrete evaluator theorems
    above retain the full natural-number payload without this premise. *)
Theorem n_denote_memory_success_canonical st rank m fuel h name:
 NRankAt st rank -> NStoreNumbersFit st -> NameStores(nStoreGraph st)m ->
 denoteMemorySyntaxName m fuel(encode h)=Some name -> nDenote st h=Some name.
Proof.
 intros Ranked Fits Stores Read;rewrite(n_denote_aux_memory st m fuel h Fits Stores)in Read.
 exact(n_denote_aux_success_canonical st rank fuel h name Ranked Read).
Qed.

Definition nResetScratch (st:NStore) (on:bool) : NStore :=
 MakeNStore(nPers st)nTablesEmpty on.

Lemma n_empty_table_view h : nTableGet nTablesEmpty h=None.
Proof.
 unfold nTableGet;cbn[nTablesEmpty nAnons nStrs nNums empty nodes].
 rewrite !nth_error_nil;repeat destruct(tag h=?_);reflexivity.
Qed.

Theorem n_view_reset st on h:
 nStoreView(nResetScratch st on)h=if persistent h then nStoreView st h else None.
Proof.
 unfold nStoreView,nResetScratch;cbn[nPers nScr nScratchOn].
 destruct(persistent h);[reflexivity|destruct on;[apply n_empty_table_view|reflexivity]].
Qed.

Theorem n_live_reset st on h:
 NLive st h -> persistent h=true -> NLive(nResetScratch st on)h.
Proof. intros[v View]Pers;exists v;rewrite n_view_reset,Pers;exact View. Qed.

Theorem n_empty_store_view h : nStoreView nStoreEmpty h=None.
Proof.
 unfold nStoreView,nStoreEmpty;cbn[nPers nScr nScratchOn].
 destruct(persistent h);[apply n_empty_table_view|reflexivity].
Qed.

Theorem n_empty_rank : NRankAt nStoreEmpty(fun _=>0%nat).
Proof.
 constructor.
 - intros h v View;rewrite n_empty_store_view in View;discriminate.
 - intros h Pers[v View];rewrite n_empty_store_view in View;discriminate.
 - intros h Scr[v View];rewrite n_empty_store_view in View;discriminate.
 - intro Off;reflexivity.
Qed.

Theorem n_reset_count st on:
 nNodeCount(nResetScratch st on)=nTableCount(nPers st).
Proof.
 unfold nNodeCount,nResetScratch;cbn[nPers nScr nTableCount nTablesEmpty nAnons nStrs nNums empty nodes List.length].
 lia.
Qed.

Theorem n_reset_rank st rank on:
 NRankAt st rank -> NRankAt(nResetScratch st on)rank.
Proof.
 intro Ranked;constructor.
 - intros h v View c Child;rewrite n_view_reset in View.
   destruct(persistent h)eqn:Pers;[|discriminate].
   destruct(n_rank_children st rank Ranked h v View c Child)as[Live[Less Lifetime]].
   split;[exact(n_live_reset st on c Live(Lifetime Pers))|split;[exact Less|exact Lifetime]].
 - intros h Pers[v View];rewrite n_view_reset,Pers in View.
   exact(n_rank_persistent st rank Ranked h Pers(ex_intro _ v View)).
 - intros h Scr[v View];rewrite n_view_reset,Scr in View;discriminate.
 - intro Off;reflexivity.
Qed.

Theorem n_enable_rank st rank:
 NRankAt st rank -> NRankAt(nEnableScratch st)rank.
Proof. exact(n_reset_rank st rank true). Qed.

Theorem n_drop_rank st rank:
 NRankAt st rank -> NRankAt(nDropScratch st)rank.
Proof. exact(n_reset_rank st rank false). Qed.

Theorem n_denote_aux_reset_persistent st rank on fuel h:
 NRankAt st rank -> persistent h=true ->
 nDenoteAux(nResetScratch st on)fuel h=nDenoteAux st fuel h.
Proof.
 intro Ranked;revert h;induction fuel as[|fuel IH];intros h Pers;[reflexivity|].
 cbn[nDenoteAux];rewrite n_view_reset,Pers.
 destruct(nStoreView st h)as[v|]eqn:View;[destruct v as[|p bytes|p number]|];try reflexivity.
 - destruct(n_rank_children st rank Ranked h(NString p bytes)View p(or_introl eq_refl))
    as[Live[Less Lifetime]].
   rewrite(IH p(Lifetime Pers));reflexivity.
 - destruct(n_rank_children st rank Ranked h(NNumber p number)View p(or_introl eq_refl))
    as[Live[Less Lifetime]].
   rewrite(IH p(Lifetime Pers));reflexivity.
Qed.

(** The canonical fuels may shrink at reset. rankP, rather than a fuel
    monotonicity claim in the wrong direction, proves the new fuel enough. *)
Theorem n_denote_reset_persistent st rank on h:
 NRankAt st rank -> persistent h=true -> nDenote(nResetScratch st on)h=nDenote st h.
Proof.
 intros Ranked Pers;unfold nDenote at 1.
 rewrite(n_denote_aux_reset_persistent st rank on(Datatypes.S(nNodeCount(nResetScratch st on)))h Ranked Pers).
 destruct(nStoreView st h)as[v|]eqn:View.
 - apply(n_denote_aux_rank_canonical st rank h(Datatypes.S(nNodeCount(nResetScratch st on)))Ranked).
   + exists v;exact View.
   + rewrite n_reset_count.
     pose proof(n_rank_persistent st rank Ranked h Pers(ex_intro _ v View));lia.
 - unfold nDenote;cbn[nDenoteAux];rewrite View;reflexivity.
Qed.

Theorem n_denote_enable_persistent st rank h:
 NRankAt st rank -> persistent h=true -> nDenote(nEnableScratch st)h=nDenote st h.
Proof. exact(n_denote_reset_persistent st rank true h). Qed.

Theorem n_denote_drop_persistent st rank h:
 NRankAt st rank -> persistent h=true -> nDenote(nDropScratch st)h=nDenote st h.
Proof. exact(n_denote_reset_persistent st rank false h). Qed.

End AguaLArenaTypedNameRank.
Print Assumptions AguaLArenaTypedNameRank.n_rank_below_node_count.
Print Assumptions AguaLArenaTypedNameRank.n_denote_aux_congr.
Print Assumptions AguaLArenaTypedNameRank.n_denote_live.
Print Assumptions AguaLArenaTypedNameRank.n_denote_unfold.
Print Assumptions AguaLArenaTypedNameRank.n_denote_aux_success_canonical.
Print Assumptions AguaLArenaTypedNameRank.n_denote_memory_success_canonical.
Print Assumptions AguaLArenaTypedNameRank.n_reset_rank.
Print Assumptions AguaLArenaTypedNameRank.n_empty_rank.
Print Assumptions AguaLArenaTypedNameRank.n_denote_drop_persistent.
