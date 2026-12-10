(** Full physical NameStores for the exact dropped graph after a successful
    literal zero reset. Typed NWF/denotation composition remains separate. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores
  AguaLArenaNullaryAppend AguaLArenaFingerprintGrowth AguaLArenaNameStringRelation
  AguaLArenaNameNumberRelation AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection
  AguaLArenaPool AguaLArenaNameStringSlices AguaLArenaScratchResetCode
  AguaLArenaScratchResetMemory AguaLArenaScratchResetFrame AguaLArenaScratchResetInvoke
  AguaLArenaScratchResetSlotLaws AguaLArenaScratchResetLogicalSlots
  AguaLArenaScratchResetNameControl AguaLArenaScratchResetPersistentTables
  AguaLArenaScratchResetPoolResult AguaLArenaScratchResetSlices.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores
  AguaLArenaNullaryAppend AguaLArenaFingerprintGrowth AguaLArenaNameStringRelation
  AguaLArenaNameNumberRelation AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection
  AguaLArenaPool AguaLArenaNameStringSlices AguaLArenaScratchResetCode
  AguaLArenaScratchResetMemory AguaLArenaScratchResetFrame AguaLArenaScratchResetInvoke
  AguaLArenaScratchResetSlotLaws AguaLArenaScratchResetLogicalSlots
  AguaLArenaScratchResetNameControl AguaLArenaScratchResetPersistentTables
  AguaLArenaScratchResetPoolResult AguaLArenaScratchResetSlices.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLArenaScratchResetNameStores.
Theorem scratch_reset_anon_store graph m : NameStores graph m ->
  bound(W 62)(words m(tier0 1))=true ->
  NullaryStore unit word NameKind(constructorSchema CAnon)(scratchResetMemory m(W 0))false
    (anonRows(persistentNames graph))(empty unit(handle NameKind)word).
Proof.
  intros Stores Ctl;pose proof Stores as[Observed[Anon[Str Num]]].
  unfold NullaryStore,StoreRelation in Anon|-*.
  destruct Anon as[[Room Base][Open[Persistent[Scratch[Low High]]]]].
  split;[split|].
  - rewrite(proj1(scratch_reset_frame m(W 0)));exact Room.
  - apply scratch_reset_epoch_bound;exact Ctl.
  - split;[rewrite scratch_reset_zero_flag by exact Ctl;reflexivity|].
    split;[apply scratch_reset_anon_persistent_tier;exact Persistent|].
    split.
    + apply tier_relation_empty.
      * apply scratch_reset_name_scratch_count;[left;reflexivity|exact Ctl].
      * apply(name_reset_logical_slots_empty graph m(W 0)CAnon Stores);[left;reflexivity|exact Ctl].
    + split.
      * apply scratch_reset_persistent_layout;[left;reflexivity|exact Low].
      * apply(name_reset_scratch_layout graph m(W 0)CAnon Stores);left;reflexivity.
Qed.
Theorem scratch_reset_string_store graph m : NameStores graph m ->
  bound(W 62)(words m(tier0 1))=true ->
  NameStringStore(scratchResetMemory m(W 0))false(strRows(persistentNames graph))
    (empty(word*list nat)(handle NameKind)word).
Proof.
  intros Stores Ctl;pose proof Stores as[Observed[Anon[Str Num]]].
  unfold NameStringStore,FingerprintStore,StoreRelation in Str|-*.
  destruct Str as[[Room Base][Open[Persistent[Scratch[Low High]]]]].
  split;[split|].
  - rewrite(proj1(scratch_reset_frame m(W 0)));exact Room.
  - apply scratch_reset_epoch_bound;exact Ctl.
  - split;[rewrite scratch_reset_zero_flag by exact Ctl;reflexivity|].
    split;[apply scratch_reset_string_persistent_tier;exact Persistent|].
    split.
    + apply tier_relation_empty.
      * apply scratch_reset_name_scratch_count;[right;left;reflexivity|exact Ctl].
      * apply(name_reset_logical_slots_empty graph m(W 0)CStr Stores);[right;left;reflexivity|exact Ctl].
    + split.
      * apply scratch_reset_persistent_layout;[right;left;reflexivity|exact Low].
      * apply(name_reset_scratch_layout graph m(W 0)CStr Stores);right;left;reflexivity.
Qed.
Theorem scratch_reset_number_store graph m : NameStores graph m ->
  bound(W 62)(words m(tier0 1))=true ->
  NameNumberStore(scratchResetMemory m(W 0))false(numRows(persistentNames graph))
    (empty(word*word)(handle NameKind)word).
Proof.
  intros Stores Ctl;pose proof Stores as[Observed[Anon[Str Num]]].
  unfold NameNumberStore,FingerprintStore,StoreRelation in Num|-*.
  destruct Num as[[Room Base][Open[Persistent[Scratch[Low High]]]]].
  split;[split|].
  - rewrite(proj1(scratch_reset_frame m(W 0)));exact Room.
  - apply scratch_reset_epoch_bound;exact Ctl.
  - split;[rewrite scratch_reset_zero_flag by exact Ctl;reflexivity|].
    split;[apply scratch_reset_number_persistent_tier;exact Persistent|].
    split.
    + apply tier_relation_empty.
      * apply scratch_reset_name_scratch_count;[right;right;reflexivity|exact Ctl].
      * apply(name_reset_logical_slots_empty graph m(W 0)CNum Stores);[right;right;reflexivity|exact Ctl].
    + split.
      * apply scratch_reset_persistent_layout;[right;right;reflexivity|exact Low].
      * apply(name_reset_scratch_layout graph m(W 0)CNum Stores);right;right;reflexivity.
Qed.
Theorem scratch_reset_name_stores graph m : NameStores graph m ->
  bound(W 62)(words m(tier0 1))=true ->
  NameStores(scratchResetNameGraph graph)(scratchResetMemory m(W 0)).
Proof.
  intros Stores Ctl;unfold NameStores;split.
  - apply scratch_reset_name_observed;[exact(proj1 Stores)|exact Ctl].
  - cbn[scratchResetNameGraph persistentNames scratchNames nameScratchOpen
      emptyNameTables anonRows strRows numRows].
    split;[apply scratch_reset_anon_store;assumption|].
    split;[apply scratch_reset_string_store;assumption|apply scratch_reset_number_store;assumption].
Qed.
Theorem scratch_reset_success_name_stores p fuel s values final graph :
  lookup p "scratch_reset"=Some exactScratchReset -> NameStores graph(heap s) ->
  invoke p(exec p fuel)"scratch_reset"[W 0]s=Ok(values,final) ->
  NameStores(scratchResetNameGraph graph)(heap final).
Proof.
  intros Code Stores Run.
  destruct(scratch_reset_success p fuel s values final(W 0)Code Run)as[Values[Final Ctl]].
  subst final;cbn[setHeap heap];apply scratch_reset_name_stores;assumption.
Qed.
Theorem scratch_reset_success_nDropScratch p fuel s values final st :
  lookup p "scratch_reset"=Some exactScratchReset -> NameStores(nStoreGraph st)(heap s) ->
  invoke p(exec p fuel)"scratch_reset"[W 0]s=Ok(values,final) ->
  NameStores(nStoreGraph(nDropScratch st))(heap final).
Proof.
  intros Code Stores Run;rewrite n_store_graph_drop.
  change(NameStores(scratchResetNameGraph(nStoreGraph st))(heap final)).
  exact(scratch_reset_success_name_stores p fuel s values final(nStoreGraph st)Code Stores Run).
Qed.
Theorem scratch_reset_success_nDropScratch_pool p fuel s values final st :
  lookup p "scratch_reset"=Some exactScratchReset -> NameStores(nStoreGraph st)(heap s) ->
  PoolOK(heap s) -> NameStringSlices(heap s) ->
  invoke p(exec p fuel)"scratch_reset"[W 0]s=Ok(values,final) ->
  NameStores(nStoreGraph(nDropScratch st))(heap final) /\ PoolOK(heap final) /\ NameStringSlices(heap final).
Proof.
  intros Code Stores Pool Slices Run;split.
  - exact(scratch_reset_success_nDropScratch p fuel s values final st Code Stores Run).
  - split;[exact(scratch_reset_success_pool_ok p fuel s values final Code Pool Run)|
      exact(scratch_reset_success_name_string_slices p fuel s values final Code Pool Slices Run)].
Qed.
End AguaLArenaScratchResetNameStores.
Print Assumptions AguaLArenaScratchResetNameStores.scratch_reset_success_nDropScratch.
Print Assumptions AguaLArenaScratchResetNameStores.scratch_reset_success_nDropScratch_pool.
