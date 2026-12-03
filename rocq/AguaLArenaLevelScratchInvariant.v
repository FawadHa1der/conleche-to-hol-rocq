(** Structural level-graph invariants across the real scratch lifecycle.
    Store.lean LStore.enableScratch/dropScratch keep the persistent tables,
    clear the scratch tables and set the flag to true/false. Their nested
    name-store updates are outside this level-graph projection.

    PersistentLevelChildren is precisely the level-child lifetime conjunct
    of pinned ConRon/Arena/WF.lean LWFAt.childOK: a persistent parent's level
    children are persistent. It is a condition on one-step stored views,
    not an assumed preservation or semantic-readback equation. The name-child
    conjunct, ranks, cons-table laws, capacity and full LStoreWF are not
    claimed here. NodeChildrenPersistent is the level part of LViewPers,
    the upstream guard on a persistent append during promotion.

    The module proves enable from a closed invariant graph, drop under the
    lifetime condition, and preservation by scratch and guarded persistent
    appends, including the accepted physical metadata calculation. It does
    not prove a whole promotion traversal, name-store lifecycle, actual
    scratch-reset source writes, or modify LevelConstructed/NameLevelState.
    A general state invariant can use LevelGraphInvariant directly; the old
    closed-only construction predicate has an explicit adapter below. *)
From Stdlib Require Import Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle
 AguaLArenaLevelGraph AguaLArenaLevelGraphView AguaLArenaLevelGraphExtension
 AguaLArenaLevelGraphAppend AguaLArenaLevelGraphAppendCases AguaLArenaLevelGraphClosed
 AguaLArenaLevelMetadataEquations AguaLArenaLevelMetadataPreservation
 AguaLArenaLevelPhysical AguaLArenaLevelPhysicalAppend AguaLArenaLevelConstruction
 AguaLArenaHandleTagTable.
Import X64Words AguaLArenaHandle
 AguaLArenaLevelGraph AguaLArenaLevelGraphView AguaLArenaLevelGraphExtension
 AguaLArenaLevelGraphAppend AguaLArenaLevelGraphAppendCases AguaLArenaLevelGraphClosed
 AguaLArenaLevelMetadataEquations AguaLArenaLevelMetadataPreservation
 AguaLArenaLevelPhysical AguaLArenaLevelPhysicalAppend AguaLArenaLevelConstruction
 AguaLArenaHandleTagTable.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelScratchInvariant.

Definition resetLevelScratch (graph:levelGraph) (on:bool) : levelGraph :=
 LevelGraph(persistentLevels graph)emptyLevelTables on.
Definition enableLevelScratch graph := resetLevelScratch graph true.
Definition dropLevelScratch graph := resetLevelScratch graph false.

Definition NodeChildrenPersistent (node:levelNode) : Prop := match node with
 | NodeSucc u=>persistent(@decode LevelKind u)=true
 | NodeMax u v | NodeIMax u v=>
   persistent(@decode LevelKind u)=true /\ persistent(@decode LevelKind v)=true
 | _=>True
 end.

Definition PersistentLevelChildren (graph:levelGraph) : Prop :=
 forall h node d,persistent(@decode LevelKind h)=true ->
 levelView graph h=Some(node,d) -> NodeChildrenPersistent node.

Definition LevelScratchInvariant graph : Prop :=
 LevelGraphInvariant graph /\ PersistentLevelChildren graph.

Local Opaque U W.

Theorem reset_level_scratch_fields graph on:
 persistentLevels(resetLevelScratch graph on)=persistentLevels graph /\
 scratchLevels(resetLevelScratch graph on)=emptyLevelTables /\
 levelScratchOpen(resetLevelScratch graph on)=on.
Proof. repeat split;reflexivity. Qed.

(** Exact option-valued equality, including nonfitting, wide, invalid-tag
    and dangling words. Reset discards every scratch view. *)
Theorem level_view_reset graph on h:
 levelView(resetLevelScratch graph on)h=
 if persistent(@decode LevelKind h) then levelView graph h else None.
Proof.
 unfold levelView,resetLevelScratch,levelRowsAt,persistent.
 cbn[persistentLevels scratchLevels levelScratchOpen].
 destruct(U h<?hmodulus).
 - destruct(tier(@decode LevelKind h)=?0);cbn[orb].
   + reflexivity.
   + destruct(isWide(@decode LevelKind h));cbn[negb andb].
     * reflexivity.
     * destruct on;[apply empty_node_at|reflexivity].
 - destruct(tier(@decode LevelKind h)=?0);reflexivity.
Qed.

Theorem level_view_persistent_frame before after h:
 persistentLevels after=persistentLevels before ->
 persistent(@decode LevelKind h)=true -> levelView after h=levelView before h.
Proof.
 intros Tables Pers;unfold persistent in Pers.
 unfold levelView,levelRowsAt;rewrite Pers;cbn[orb];rewrite Tables;reflexivity.
Qed.

Theorem level_view_closed_scratch graph h:
 levelScratchOpen graph=false -> persistent(@decode LevelKind h)=false ->
 levelView graph h=None.
Proof.
 intros Closed Scr;unfold persistent in Scr;unfold levelView;rewrite Closed,Scr.
 destruct(U h<?hmodulus);[destruct(isWide(@decode LevelKind h));reflexivity|reflexivity].
Qed.

Theorem level_view_closed_persistent graph h node d:
 levelScratchOpen graph=false -> levelView graph h=Some(node,d) ->
 persistent(@decode LevelKind h)=true.
Proof.
 intros Closed View;destruct(persistent(@decode LevelKind h))eqn:Pers;[reflexivity|].
 rewrite(level_view_closed_scratch graph h Closed Pers)in View;discriminate.
Qed.

Theorem level_view_reset_closed graph on h:
 levelScratchOpen graph=false -> levelView(resetLevelScratch graph on)h=levelView graph h.
Proof.
 intro Closed;rewrite level_view_reset.
 destruct(persistent(@decode LevelKind h))eqn:Pers;[reflexivity|].
 symmetry;exact(level_view_closed_scratch graph h Closed Pers).
Qed.

Theorem level_present_reset graph on h:
 LevelPresent graph h -> persistent(@decode LevelKind h)=true ->
 LevelPresent(resetLevelScratch graph on)h.
Proof.
 intros [node[d View]] Pers;exists node,d;rewrite level_view_reset,Pers;exact View.
Qed.

Theorem node_children_present_reset graph on node:
 NodeChildrenPresent graph node -> NodeChildrenPersistent node ->
 NodeChildrenPresent(resetLevelScratch graph on)node.
Proof.
 destruct node as[|u|u v|u v|n];cbn[NodeChildrenPresent NodeChildrenPersistent].
 - intros _ _;exact I.
 - apply level_present_reset.
 - intros [U V][P Q];split;[exact(level_present_reset graph on u U P)|exact(level_present_reset graph on v V Q)].
 - intros [U V][P Q];split;[exact(level_present_reset graph on u U P)|exact(level_present_reset graph on v V Q)].
 - intros _ _;exact I.
Qed.

Theorem node_children_present_closed graph node:
 levelScratchOpen graph=false -> NodeChildrenPresent graph node -> NodeChildrenPersistent node.
Proof.
 intro Closed;destruct node as[|u|u v|u v|n];cbn[NodeChildrenPresent NodeChildrenPersistent].
 - intros _;exact I.
 - intros [nd[d View]];exact(level_view_closed_persistent graph u nd d Closed View).
 - intros [[nu[du U]][nv[dv V]]];split.
   + exact(level_view_closed_persistent graph u nu du Closed U).
   + exact(level_view_closed_persistent graph v nv dv Closed V).
 - intros [[nu[du U]][nv[dv V]]];split.
   + exact(level_view_closed_persistent graph u nu du Closed U).
   + exact(level_view_closed_persistent graph v nv dv Closed V).
 - intros _;exact I.
Qed.

Theorem persistent_children_closed graph:
 levelScratchOpen graph=false -> LevelGraphClosed graph -> PersistentLevelChildren graph.
Proof.
 intros Off Closed h node d Pers View.
 exact(node_children_present_closed graph node Off(Closed h node d View)).
Qed.

Theorem graph_hasparam_reset_persistent graph on h:
 persistent(@decode LevelKind h)=true ->
 graphHasParam(resetLevelScratch graph on)h=graphHasParam graph h.
Proof. intro Pers;unfold graphHasParam;rewrite level_view_reset,Pers;reflexivity. Qed.

Theorem node_metadata_reset graph on node:
 NodeChildrenPersistent node -> nodeMetadata(resetLevelScratch graph on)node=nodeMetadata graph node.
Proof.
 destruct node as[|u|u v|u v|n];cbn[NodeChildrenPersistent nodeMetadata].
 - intros _;reflexivity.
 - apply graph_hasparam_reset_persistent.
 - intros [P Q];rewrite(graph_hasparam_reset_persistent graph on u P),
    (graph_hasparam_reset_persistent graph on v Q);reflexivity.
 - intros [P Q];rewrite(graph_hasparam_reset_persistent graph on u P),
    (graph_hasparam_reset_persistent graph on v Q);reflexivity.
 - intros _;reflexivity.
Qed.

Theorem persistent_children_reset graph on:
 PersistentLevelChildren graph -> PersistentLevelChildren(resetLevelScratch graph on).
Proof.
 intros Children h node d Pers View;rewrite level_view_reset,Pers in View.
 exact(Children h node d Pers View).
Qed.

Theorem reset_level_graph_invariant graph on:
 LevelGraphInvariant graph -> PersistentLevelChildren graph ->
 LevelGraphInvariant(resetLevelScratch graph on).
Proof.
 intros [[P S][Closed Metadata]] Children;split.
 - split;[exact P|exact(proj1 empty_level_graph_sized)].
 - split.
   + intros h node d View;rewrite level_view_reset in View.
     destruct(persistent(@decode LevelKind h))eqn:Pers;[|discriminate].
     exact(node_children_present_reset graph on node(Closed h node d View)(Children h node d Pers View)).
   + intros h node d View;rewrite level_view_reset in View.
     destruct(persistent(@decode LevelKind h))eqn:Pers;[|discriminate].
     rewrite(node_metadata_reset graph on node(Children h node d Pers View)).
     exact(Metadata h node d View).
Qed.

Theorem reset_level_scratch_invariant graph on:
 LevelScratchInvariant graph -> LevelScratchInvariant(resetLevelScratch graph on).
Proof.
 intros [Invariant Children];split.
 - exact(reset_level_graph_invariant graph on Invariant Children).
 - exact(persistent_children_reset graph on Children).
Qed.

Theorem enable_level_scratch_closed graph:
 levelScratchOpen graph=false -> LevelGraphInvariant graph ->
 LevelScratchInvariant(enableLevelScratch graph).
Proof.
 intros Off Invariant;unfold enableLevelScratch;apply reset_level_scratch_invariant.
 split;[exact Invariant|apply persistent_children_closed;[exact Off|exact(proj1(proj2 Invariant))]].
Qed.

Theorem enable_level_graph_closed graph:
 levelScratchOpen graph=false -> LevelGraphInvariant graph ->
 LevelGraphInvariant(enableLevelScratch graph).
Proof. intros Off Invariant;exact(proj1(enable_level_scratch_closed graph Off Invariant)). Qed.

Theorem drop_level_graph_invariant graph:
 LevelGraphInvariant graph -> PersistentLevelChildren graph ->
 LevelGraphInvariant(dropLevelScratch graph).
Proof. apply reset_level_graph_invariant. Qed.

Theorem drop_level_scratch_invariant graph:
 LevelScratchInvariant graph -> LevelScratchInvariant(dropLevelScratch graph).
Proof. apply reset_level_scratch_invariant. Qed.

Theorem persistent_children_scratch_append graph node d handle:
 PersistentLevelChildren graph ->
 PersistentLevelChildren(appendLevelGraph graph true node d handle).
Proof.
 intros Children h old dd Pers View.
 rewrite(level_view_persistent_frame graph(appendLevelGraph graph true node d handle)h eq_refl Pers)in View.
 exact(Children h old dd Pers View).
Qed.

(** The added-child condition is the level portion of upstream LViewPers.
    It is needed when appending to persistent tables while scratch is open;
    children merely being present would allow a dangling edge after drop. *)
Theorem persistent_children_persistent_append graph node d handle:
 LevelGraphSized graph -> PersistentLevelChildren graph -> NodeChildrenPersistent node ->
 PersistentLevelChildren(appendLevelGraph graph false node d handle).
Proof.
 intros Sized Children New h old dd Pers View.
 destruct(level_graph_append_cases graph false node d handle h old dd Sized View)
  as[Previous|[Same Metadata]].
 - exact(Children h old dd Pers Previous).
 - subst old;exact New.
Qed.

(** These structural append theorems do not need capacity or cons-map
    premises. Those remain necessary for a full source interning contract.
    The scratch theorem therefore also applies to every valid open-scratch
    append; it does not assert that a closed-scratch append is source code. *)
Theorem scratch_append_level_invariant graph node handle:
 LevelScratchInvariant graph -> NodeChildrenPresent graph node ->
 LevelScratchInvariant(appendLevelGraph graph true node(nodeMetadata graph node)handle).
Proof.
 intros [Invariant Children] Present;split.
 - exact(append_level_graph_invariant graph true node handle Invariant Present).
 - exact(persistent_children_scratch_append graph node(nodeMetadata graph node)handle Children).
Qed.

Theorem persistent_append_level_invariant graph node handle:
 LevelScratchInvariant graph -> NodeChildrenPresent graph node -> NodeChildrenPersistent node ->
 LevelScratchInvariant(appendLevelGraph graph false node(nodeMetadata graph node)handle).
Proof.
 intros [Invariant Children] Present New;split.
 - exact(append_level_graph_invariant graph false node handle Invariant Present).
 - exact(persistent_children_persistent_append graph node(nodeMetadata graph node)handle
    (proj1 Invariant)Children New).
Qed.

Theorem persistent_append_level_closed graph node handle:
 levelScratchOpen graph=false -> LevelGraphInvariant graph -> NodeChildrenPresent graph node ->
 LevelScratchInvariant(appendLevelGraph graph false node(nodeMetadata graph node)handle).
Proof.
 intros Off Invariant Present;apply persistent_append_level_invariant.
 - split;[exact Invariant|exact(persistent_children_closed graph Off(proj1(proj2 Invariant)))].
 - exact Present.
 - exact(node_children_present_closed graph node Off Present).
Qed.

Theorem physical_scratch_append_level_invariant graph m node handle:
 LevelScratchInvariant graph -> LevelObserved graph m -> NodeChildrenPresent graph node ->
 LevelScratchInvariant(appendLevelGraph graph true node(physicalNodeMetadata arenaTagTable m node)handle).
Proof.
 intros Invariant Observed Present;rewrite(physical_node_metadata graph m node Observed Present).
 exact(scratch_append_level_invariant graph node handle Invariant Present).
Qed.

Theorem physical_persistent_append_level_invariant graph m node handle:
 LevelScratchInvariant graph -> LevelObserved graph m -> NodeChildrenPresent graph node ->
 NodeChildrenPersistent node ->
 LevelScratchInvariant(appendLevelGraph graph false node(physicalNodeMetadata arenaTagTable m node)handle).
Proof.
 intros Invariant Observed Present Children;rewrite(physical_node_metadata graph m node Observed Present).
 exact(persistent_append_level_invariant graph node handle Invariant Present Children).
Qed.

(** The old construction predicate has no enable/drop constructors. This
    theorem makes its restriction explicit rather than silently treating it
    as an invariant covering open scratch tiers. *)
Theorem constructed_level_scratch_closed graph:
 LevelConstructed graph -> levelScratchOpen graph=false.
Proof.
 intro Built;induction Built as[|graph m scratch node handle Built IH Observed Children].
 - reflexivity.
 - unfold appendLevelGraph;destruct scratch;exact IH.
Qed.

Theorem constructed_level_scratch_invariant graph:
 LevelConstructed graph -> LevelScratchInvariant graph.
Proof.
 intro Built;pose proof(constructed_level_invariant graph Built)as Invariant.
 split;[exact Invariant|].
 exact(persistent_children_closed graph(constructed_level_scratch_closed graph Built)
  (proj1(proj2 Invariant))).
Qed.

End AguaLArenaLevelScratchInvariant.
Print Assumptions AguaLArenaLevelScratchInvariant.level_view_reset.
Print Assumptions AguaLArenaLevelScratchInvariant.enable_level_scratch_closed.
Print Assumptions AguaLArenaLevelScratchInvariant.drop_level_graph_invariant.
Print Assumptions AguaLArenaLevelScratchInvariant.drop_level_scratch_invariant.
Print Assumptions AguaLArenaLevelScratchInvariant.scratch_append_level_invariant.
Print Assumptions AguaLArenaLevelScratchInvariant.persistent_append_level_invariant.
Print Assumptions AguaLArenaLevelScratchInvariant.physical_scratch_append_level_invariant.
Print Assumptions AguaLArenaLevelScratchInvariant.physical_persistent_append_level_invariant.
Print Assumptions AguaLArenaLevelScratchInvariant.constructed_level_scratch_closed.
Print Assumptions AguaLArenaLevelScratchInvariant.constructed_level_scratch_invariant.
