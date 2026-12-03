(** Full concrete LWFAt discharges the stored leaf flags and structural
    LevelGraphInvariant required by the physical singleton bridge.
    Actual row indices have canonical narrow handles by capP/capS; a live
    scratch row forces scratchOn by scrOff. derExact therefore constrains
    EVERY stored zero/param record, while sizedP/sizedS supplies alignment.
    Child liveness then yields projected child views and derExact yields the
    local successor/max/imax flag equations. No semantic equation is a
    premise, and no history restricted to closed scratch stores is used.

    All handle words are exact encodings of their typed source handles.
    Numeric name payload representation is not needed for these structural
    conclusions. The actual NameStores/LevelStores physical relations remain
    premises when packaging NameLevelInvariant; their establishment for all
    reachable heaps, String/hash realization and native execution are not
    claimed. Wide parameter view rejection is retained by the existing
    option-valued projection; no unconditional derived/view equality is used. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTableMap AguaLArenaColumns AguaLArenaUniverseListTables
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection
 AguaLArenaTypedLevelRank AguaLArenaTypedLevelOperations AguaLArenaTypedLevelWF
 AguaLArenaTypedLevelRows AguaLArenaTypedLevelProjection AguaLArenaTypedLevelFlag
 AguaLArenaLevelGraph AguaLArenaLevelGraphClosed AguaLArenaLevelGraphAppend
 AguaLArenaLevelMetadataEquations AguaLArenaLevelMetadataPreservation AguaLArenaLevelSyntax
 AguaLArenaNameStores AguaLArenaLevelStores AguaLArenaNameLevelInvariant.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaTableMap
 AguaLArenaColumns AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection AguaLArenaTypedLevelRank
 AguaLArenaTypedLevelOperations AguaLArenaTypedLevelWF AguaLArenaTypedLevelRows
 AguaLArenaTypedLevelProjection AguaLArenaTypedLevelFlag AguaLArenaLevelGraph
 AguaLArenaLevelGraphClosed AguaLArenaLevelGraphAppend AguaLArenaLevelMetadataEquations
 AguaLArenaLevelMetadataPreservation AguaLArenaLevelSyntax AguaLArenaNameStores
 AguaLArenaLevelStores AguaLArenaNameLevelInvariant.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedLevelWFProjection.

Theorem l_wf_tier_sized hashes st rank scratch : LWFAt hashes st rank ->
 LTablesSized(lTierTables st scratch).
Proof.
 intro WF;destruct scratch;[exact(l_wf_sized_s hashes st rank WF)|exact(l_wf_sized_p hashes st rank WF)].
Qed.

Theorem l_wf_tier_leaf_flags hashes st rank scratch : LWFAt hashes st rank ->
 LTableLeafFlags(lTierTables st scratch).
Proof.
 intro WF;destruct(l_wf_tier_sized hashes st rank scratch WF)as[Zero[Succ[Max[IMax Param]]]].
 split;split.
 - exact Zero.
 - intros i x Row;destruct x.
   change(levelHasParameter(lRowDerived(lTierTables st scratch)i LZeroView)=false).
   rewrite(l_wf_row_derived hashes st rank scratch i LZeroView WF Row);reflexivity.
 - exact Param.
 - intros i n Row.
   change(levelHasParameter(lRowDerived(lTierTables st scratch)i(LParamView n))=true).
   rewrite(l_wf_row_derived hashes st rank scratch i(LParamView n)WF Row);reflexivity.
Qed.

Theorem l_wf_leaf_flags hashes st rank : LWFAt hashes st rank -> LevelLeafFlags st.
Proof.
 intro WF;split;[exact(l_wf_tier_leaf_flags hashes st rank false WF)|
  exact(l_wf_tier_leaf_flags hashes st rank true WF)].
Qed.

Theorem l_tables_words_sized tb : LTablesSized tb -> LevelRowsSized(lTablesWords tb).
Proof.
 intro Sized;unfold LevelRowsSized,lTablesWords,levelTableWords,tableMap.
 cbn[zeroRows succRows maxRows imaxRows paramRows nodes derived].
 rewrite !map_length;exact Sized.
Qed.

Theorem l_wf_graph_sized hashes st rank : LWFAt hashes st rank -> LevelGraphSized(lStoreGraph st).
Proof.
 intro WF;split;apply l_tables_words_sized;
 [exact(l_wf_sized_p hashes st rank WF)|exact(l_wf_sized_s hashes st rank WF)].
Qed.

Theorem l_wf_encoded_view hashes st rank h v : LWFAt hashes st rank ->
 lStoreView st h=Some v ->
 levelView(lStoreGraph st)(encode h)=Some(lNodeWords v,hpWord(lStoreDerived st h)).
Proof.
 intros WF View;rewrite(l_store_view_projection st(encode h)
  (l_wf_leaf_flags hashes st rank WF)(encoded_handle_fit LevelKind h)),decode_encode,View;reflexivity.
Qed.

Theorem l_wf_graph_present hashes st rank h : LWFAt hashes st rank -> LLive st h ->
 LevelPresent(lStoreGraph st)(encode h).
Proof.
 intros WF[v View];exists(lNodeWords v),(hpWord(lStoreDerived st h)).
 exact(l_wf_encoded_view hashes st rank h v WF View).
Qed.

Theorem l_wf_graph_hasparam hashes st rank h : LWFAt hashes st rank -> LLive st h ->
 graphHasParam(lStoreGraph st)(encode h)=hpWord(lStoreDerived st h).
Proof.
 intros WF[v View];unfold graphHasParam.
 rewrite(l_wf_encoded_view hashes st rank h v WF View);reflexivity.
Qed.

Theorem l_wf_graph_closed hashes st rank : LWFAt hashes st rank -> LevelGraphClosed(lStoreGraph st).
Proof.
 intros WF w node d View.
 destruct(l_store_successful_view st w node d(l_wf_leaf_flags hashes st rank WF)View)
  as[v[Read[Node Data]]].
 subst node;destruct v as[|u|u v|u v|n];cbn[lNodeWords NodeChildrenPresent];try exact I.
 - apply(l_wf_graph_present hashes st rank u WF).
   exact(proj1(l_wf_children hashes st rank WF(@decode LevelKind w)(LSuccView u)Read u(or_introl eq_refl))).
 - split.
   + apply(l_wf_graph_present hashes st rank u WF).
     exact(proj1(l_wf_children hashes st rank WF(@decode LevelKind w)(LMaxView u v)Read u(or_introl eq_refl))).
   + apply(l_wf_graph_present hashes st rank v WF).
     exact(proj1(l_wf_children hashes st rank WF(@decode LevelKind w)(LMaxView u v)Read v(or_intror(or_introl eq_refl)))).
 - split.
   + apply(l_wf_graph_present hashes st rank u WF).
     exact(proj1(l_wf_children hashes st rank WF(@decode LevelKind w)(LIMaxView u v)Read u(or_introl eq_refl))).
   + apply(l_wf_graph_present hashes st rank v WF).
     exact(proj1(l_wf_children hashes st rank WF(@decode LevelKind w)(LIMaxView u v)Read v(or_intror(or_introl eq_refl)))).
Qed.

Theorem l_wf_metadata_equations hashes st rank : LWFAt hashes st rank -> MetadataEquations(lStoreGraph st).
Proof.
 intros WF w node d View.
 destruct(l_store_successful_view st w node d(l_wf_leaf_flags hashes st rank WF)View)
  as[v[Read[Node Data]]].
 rewrite Node,Data,(l_wf_der_exact hashes st rank WF(@decode LevelKind w)v Read).
 destruct v as[|u|u v|u v|n];cbn[lNodeWords nodeMetadata lStoreDerOfView hpWord levelHasParameter];try reflexivity.
 - rewrite(l_wf_graph_hasparam hashes st rank u WF
    (proj1(l_wf_children hashes st rank WF(@decode LevelKind w)(LSuccView u)Read u(or_introl eq_refl))));reflexivity.
 - rewrite(l_wf_graph_hasparam hashes st rank u WF
    (proj1(l_wf_children hashes st rank WF(@decode LevelKind w)(LMaxView u v)Read u(or_introl eq_refl)))),
    (l_wf_graph_hasparam hashes st rank v WF
    (proj1(l_wf_children hashes st rank WF(@decode LevelKind w)(LMaxView u v)Read v(or_intror(or_introl eq_refl))))).
   symmetry;apply bool_word_or.
 - rewrite(l_wf_graph_hasparam hashes st rank u WF
    (proj1(l_wf_children hashes st rank WF(@decode LevelKind w)(LIMaxView u v)Read u(or_introl eq_refl)))),
    (l_wf_graph_hasparam hashes st rank v WF
    (proj1(l_wf_children hashes st rank WF(@decode LevelKind w)(LIMaxView u v)Read v(or_intror(or_introl eq_refl))))).
   symmetry;apply bool_word_or.
Qed.

Theorem l_wf_graph_invariant hashes st rank : LWFAt hashes st rank -> LevelGraphInvariant(lStoreGraph st).
Proof.
 intro WF;split;[exact(l_wf_graph_sized hashes st rank WF)|split].
 - exact(l_wf_graph_closed hashes st rank WF).
 - exact(l_wf_metadata_equations hashes st rank WF).
Qed.

Theorem l_store_wf_leaf_flags hashes st : LStoreWF hashes st -> LevelLeafFlags st.
Proof. intros[rank WF];exact(l_wf_leaf_flags hashes st rank WF). Qed.
Theorem l_store_wf_graph_invariant hashes st : LStoreWF hashes st -> LevelGraphInvariant(lStoreGraph st).
Proof. intros[rank WF];exact(l_wf_graph_invariant hashes st rank WF). Qed.

(** These remaining premises describe actual heap tables, not semantic
    readback. The graph invariant and leaf flags now follow from full WF. *)
Theorem l_wf_name_level_invariant hashes st rank m : LWFAt hashes st rank ->
 NameStores(nStoreGraph(lNames st))m -> LevelStores(lStoreGraph st)m ->
 NameLevelInvariant(nStoreGraph(lNames st))(lStoreGraph st)m.
Proof.
 intros WF Names Levels;constructor;[exact Names|exact Levels|exact(l_wf_graph_invariant hashes st rank WF)].
Qed.

Theorem l_wf_syntax_flag hashes st rank names fuel w level : LWFAt hashes st rank ->
 denoteSyntaxLevel names(lStoreGraph st)fuel w=Some level ->
 levelHasParameter(lStoreDerived st(@decode LevelKind w))=syntaxHasParam level.
Proof.
 intros WF Read;exact(typed_level_syntax_flag_equations names st fuel w level
  (l_wf_leaf_flags hashes st rank WF)(l_wf_metadata_equations hashes st rank WF)Read).
Qed.

End AguaLArenaTypedLevelWFProjection.
Print Assumptions AguaLArenaTypedLevelWFProjection.l_wf_leaf_flags.
Print Assumptions AguaLArenaTypedLevelWFProjection.l_wf_graph_closed.
Print Assumptions AguaLArenaTypedLevelWFProjection.l_wf_metadata_equations.
Print Assumptions AguaLArenaTypedLevelWFProjection.l_wf_graph_invariant.
Print Assumptions AguaLArenaTypedLevelWFProjection.l_wf_name_level_invariant.
Print Assumptions AguaLArenaTypedLevelWFProjection.l_wf_syntax_flag.
