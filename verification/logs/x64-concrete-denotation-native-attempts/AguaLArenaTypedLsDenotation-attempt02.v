(** Exact pinned ConRon/Arena/Denote.lean:173-181 level-list denotation.
    There is no recursion through LsIdx and no list fuel: a finite fold calls
    canonical lDenote on each typed level handle in the concrete stored view.
    Thus every element uses the nested LStore's nodeCount+1 and every level
    parameter uses that LStore's actual NStore at its own nodeCount+1.

    The graph and physical-name/pool readback equations below are equalities
    of options, including failure. They do not shrink an arbitrary successful
    fuel, postulate total denotation, or assume that arbitrary cons-map hits
    return the requested view. The final checked-intern theorem requires an
    actual post-state physical view and derives its typed view from columns.

    Full store WF/ranks, source String validity, abstract hash realization,
    native/x64 execution and derivation of the physical representation for
    all reachable states remain separate obligations. Memory specialization
    uses real list records/pool and name reads; level nodes still use the
    explicitly projected graph. Existing-hit metadata is not certified here. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaLArenaHandle
 AguaLArenaUniverseListKeys AguaLArenaUniverseListTables
 AguaLArenaTypedNameLevelStore AguaLArenaTypedLsStore
 AguaLArenaTypedNameProjection AguaLArenaTypedLevelProjection
 AguaLArenaTypedLevelDenotation AguaLArenaTypedStoreProjection
 AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListSyntax AguaLArenaUniverseListColumnStore.
Import ListNotations X64Words AguaLArenaHandle
 AguaLArenaUniverseListKeys AguaLArenaUniverseListTables
 AguaLArenaTypedNameLevelStore AguaLArenaTypedLsStore
 AguaLArenaTypedNameProjection AguaLArenaTypedLevelProjection
 AguaLArenaTypedLevelDenotation AguaLArenaTypedStoreProjection
 AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListSyntax AguaLArenaUniverseListColumnStore.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedLsDenotation.

Fixpoint lDenoteList (st:LStore) (us:LsNodeView) : option(list Syntax.Level) :=
 match us with
 | []=>Some[]
 | u::rest=>match lDenote st u,lDenoteList st rest with
   | Some level,Some levels=>Some(level::levels)
   | _,_=>None
   end
 end.

Definition lsDenote (st:LsStore) (h:handle LevelsKind) : option(list Syntax.Level) :=
 match lsStoreView st h with
 | None=>None
 | Some us=>lDenoteList(lsLevels st)us
 end.

Theorem l_denote_list_nil st : lDenoteList st []=Some[].
Proof. reflexivity. Qed.

Theorem l_denote_list_singleton st h :
 lDenoteList st[h]=option_map(fun level=>[level])(lDenote st h).
Proof. cbn[lDenoteList];destruct(lDenote st h);reflexivity. Qed.

Theorem ls_denote_view st h us : lsStoreView st h=Some us ->
 lsDenote st h=lDenoteList(lsLevels st)us.
Proof. intro View;unfold lsDenote;rewrite View;reflexivity. Qed.

Theorem ls_denote_absent st h : lsStoreView st h=None -> lsDenote st h=None.
Proof. intro View;unfold lsDenote;rewrite View;reflexivity. Qed.

Theorem ls_denote_singleton st h u : lsStoreView st h=Some[u] ->
 lsDenote st h=option_map(fun level=>[level])(lDenote(lsLevels st)u).
Proof. intro View;rewrite(ls_denote_view st h[u]View);apply l_denote_list_singleton. Qed.

(** This source-side characterization needs no machine-number bounds. *)
Theorem l_denote_list_spec st us values :
 lDenoteList st us=Some values <-> Forall2(fun h value=>lDenote st h=Some value)us values.
Proof.
 revert values;induction us as[|u us IH];intro values;cbn[lDenoteList];split.
 - intro Read;injection Read as Same;subst values;constructor.
 - intro Read;inversion Read;reflexivity.
 - destruct(lDenote st u)as[level|]eqn:Head;[|discriminate].
   destruct(lDenoteList st us)as[levels|]eqn:Tail;[|discriminate].
   intro Read;injection Read as Same;subst values;constructor;
   [exact Head|apply IH;reflexivity].
 - intro Read;inversion Read as[|u' level us' levels Head Tail];subst.
   rewrite Head,(proj2(IH levels)Tail);reflexivity.
Qed.

Theorem l_denote_list_projection st us : NStoreNumbersFit(lNames st) ->
 readUniverseHandles(canonicalLevelReader st)(lsWords us)=lDenoteList st us.
Proof.
 intro Fits;induction us as[|u us IH];[reflexivity|].
 unfold lsWords in IH.
 cbn[lsWords map readUniverseHandles lDenoteList].
 rewrite(l_store_denote_projection st u Fits),IH;reflexivity.
Qed.

Theorem l_denote_list_memory st m us :
 NStoreNumbersFit(lNames st) -> NameStores(nStoreGraph(lNames st))m ->
 readUniverseHandles(canonicalMemoryLevelReader st m)(lsWords us)=lDenoteList st us.
Proof.
 intros Fits Names;induction us as[|u us IH];[reflexivity|].
 unfold lsWords in IH.
 cbn[lsWords map readUniverseHandles lDenoteList].
 rewrite(l_store_denote_memory st m u Fits Names),IH;reflexivity.
Qed.

Theorem ls_denote_projection st h : NStoreNumbersFit(lNames(lsLevels st)) ->
 denoteUniverseList(lsStoreGraph st)(canonicalLevelReader(lsLevels st))(encode h)=lsDenote st h.
Proof.
 intro Fits;unfold denoteUniverseList,lsDenote;rewrite ls_store_encoded_view.
 destruct(lsStoreView st h)as[us|];cbn[option_map];
 [apply l_denote_list_projection;exact Fits|reflexivity].
Qed.

Theorem ls_denote_projection_word st w :
 NStoreNumbersFit(lNames(lsLevels st)) -> U w<hmodulus ->
 denoteUniverseList(lsStoreGraph st)(canonicalLevelReader(lsLevels st))w=
 lsDenote st(@decode LevelsKind w).
Proof.
 intros Fits Fit;rewrite <-(encode_decode LevelsKind w Fit)at 1.
 apply ls_denote_projection;exact Fits.
Qed.

Theorem ls_denote_observed_memory st m h :
 NStoreNumbersFit(lNames(lsLevels st)) -> NameStores(nStoreGraph(lNames(lsLevels st)))m ->
 UniverseListsObserved(lsStoreGraph st)m ->
 denoteMemoryUniverseList(lStoreGraph(lsLevels st))m
  (canonicalNameFuel(lsLevels st))(canonicalLevelFuel(lsLevels st))(encode h)=lsDenote st h.
Proof.
 intros Fits Names Observed;unfold denoteMemoryUniverseList,lsDenote.
 rewrite(ls_store_observed_encoded_view st m h Observed).
 destruct(lsStoreView st h)as[us|];cbn[option_map];[|reflexivity].
 apply l_denote_list_memory;assumption.
Qed.

Theorem ls_denote_columns_memory st m h :
 NStoreNumbersFit(lNames(lsLevels st)) -> NameStores(nStoreGraph(lNames(lsLevels st)))m ->
 UniverseListColumns m(lsScratchOn st)(lsTableWords(lsPers st))(lsTableWords(lsScr st)) ->
 denoteMemoryUniverseList(lStoreGraph(lsLevels st))m
  (canonicalNameFuel(lsLevels st))(canonicalLevelFuel(lsLevels st))(encode h)=lsDenote st h.
Proof.
 intros Fits Names Columns;apply ls_denote_observed_memory;
 [exact Fits|exact Names|apply ls_store_columns_observed;exact Columns].
Qed.

Theorem ls_denote_columns_memory_word st m w :
 NStoreNumbersFit(lNames(lsLevels st)) -> NameStores(nStoreGraph(lNames(lsLevels st)))m ->
 UniverseListColumns m(lsScratchOn st)(lsTableWords(lsPers st))(lsTableWords(lsScr st)) ->
 U w<hmodulus ->
 denoteMemoryUniverseList(lStoreGraph(lsLevels st))m
  (canonicalNameFuel(lsLevels st))(canonicalLevelFuel(lsLevels st))w=
 lsDenote st(@decode LevelsKind w).
Proof.
 intros Fits Names Columns Fit;rewrite <-(encode_decode LevelsKind w Fit)at 1.
 apply ls_denote_columns_memory;assumption.
Qed.

(** Checked list interning leaves the whole nested level/name store intact.
    Thus its canonical fuels are unchanged exactly, not merely bounded by
    a later successful fuel. *)
Theorem ls_intern_checked_canonical_fuels mixHash st key h st' :
 lsStoreInternChecked mixHash st key=Some(h,st') ->
 canonicalNameFuel(lsLevels st')=canonicalNameFuel(lsLevels st) /\
 canonicalLevelFuel(lsLevels st')=canonicalLevelFuel(lsLevels st).
Proof.
 intro Run;destruct(ls_store_intern_checked_preserves_levels mixHash st key h st' Run)as[Levels On].
 rewrite Levels;split;reflexivity.
Qed.

Theorem ls_denote_intern_checked_preserves mixHash st key h st' observed values :
 lsStoreInternChecked mixHash st key=Some(h,st') ->
 lsDenote st observed=Some values -> lsDenote st' observed=Some values.
Proof.
 intros Run Read;unfold lsDenote in Read|-*.
 destruct(lsStoreView st observed)as[us|]eqn:View;[|discriminate].
 rewrite(ls_store_intern_checked_preserves_view mixHash st key h st' observed us Run View).
 destruct(ls_store_intern_checked_preserves_levels mixHash st key h st' Run)as[Levels On].
 rewrite Levels;exact Read.
Qed.

(** This result deliberately requires the returned handle's real post-view.
    Raw checked interning alone allows an arbitrary preexisting cons entry;
    no cons correctness or cache-hit view theorem is smuggled into denotation. *)
Theorem ls_denote_intern_checked_physical_view mixHash st key h st' m :
 lsStoreInternChecked mixHash st key=Some(h,st') ->
 UniverseListColumns m(lsScratchOn st')(lsTableWords(lsPers st'))(lsTableWords(lsScr st')) ->
 physicalUniverseListView m(encode h)=Some(lsWords key) ->
 lsDenote st' h=lDenoteList(lsLevels st)key.
Proof.
 intros Run Columns Physical.
 pose proof(proj1(ls_store_columns_view_some st' m h key Columns)Physical)as View.
 rewrite(ls_denote_view st' h key View).
 destruct(ls_store_intern_checked_preserves_levels mixHash st key h st' Run)as[Levels On].
 rewrite Levels;reflexivity.
Qed.

Theorem ls_denote_intern_checked_physical_singleton mixHash st u h st' m :
 lsStoreInternChecked mixHash st[u]=Some(h,st') ->
 UniverseListColumns m(lsScratchOn st')(lsTableWords(lsPers st'))(lsTableWords(lsScr st')) ->
 physicalUniverseListView m(encode h)=Some[encode u] ->
 lsDenote st' h=option_map(fun level=>[level])(lDenote(lsLevels st)u).
Proof.
 intros Run Columns Physical.
 rewrite(ls_denote_intern_checked_physical_view mixHash st[u]h st' m Run Columns Physical).
 apply l_denote_list_singleton.
Qed.

End AguaLArenaTypedLsDenotation.
Print Assumptions AguaLArenaTypedLsDenotation.l_denote_list_spec.
Print Assumptions AguaLArenaTypedLsDenotation.ls_denote_projection.
Print Assumptions AguaLArenaTypedLsDenotation.ls_denote_columns_memory_word.
Print Assumptions AguaLArenaTypedLsDenotation.ls_denote_intern_checked_preserves.
Print Assumptions AguaLArenaTypedLsDenotation.ls_denote_intern_checked_physical_singleton.
