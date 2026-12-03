(** The literal pinned staged-program entries. Every lookup obligation is
    discharged by the existing checker definition certificates. Execution
    is still partial correctness of the actual L interpreter, not native
    x64 execution or a claim that every allocation has sufficient memory. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import AguaL AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedNameProjection AguaLArenaTypedLevelProjection AguaLArenaTypedNameWF AguaLArenaTypedLevelWF
 AguaLArenaNameStores AguaLArenaLevelStores AguaLArenaTypedState AguaLArenaTypedNameInternState
 AguaLArenaTypedLevelInternState AguaLArenaInitialStorage AguaLArenaInitialLevels
 AguaLTypedNullaryIntern AguaCheckerSourceProgram AguaCheckerNullaryFind AguaCheckerNullaryPush AguaCheckerNullaryIntern.
Import ListNotations AguaL AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedNameProjection AguaLArenaTypedLevelProjection AguaLArenaTypedNameWF AguaLArenaTypedLevelWF
 AguaLArenaNameStores AguaLArenaLevelStores AguaLArenaTypedState AguaLArenaTypedNameInternState
 AguaLArenaTypedLevelInternState AguaLArenaInitialStorage AguaLArenaInitialLevels AguaLTypedNullaryIntern.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLTypedNullaryInternLoaded.
Local Opaque AguaCheckerSourceProgram.

Theorem intern_nanon hashes st rank fuel s values final :
 NWFAt hashes st rank -> NameStores(nStoreGraph st)(heap s) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_nanon"[]s=Ok(values,final) ->
 NAnonExecution hashes st rank s values final.
Proof.
 intros WF Stores Run;exact(nanon_actual hashes st rank AguaCheckerSourceProgram fuel
  "intern_nanon" "nanon_find" "nanon_push" checker_nanon_push_growth s values final WF Stores
  checker_nanon_find_lookup checker_nanon_push_lookup checker_intern_nanon_lookup Run).
Qed.
Theorem intern_zero hashes st rank fuel s values final :
 LWFAt hashes st rank -> LevelStores(lStoreGraph st)(heap s) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_zero"[]s=Ok(values,final) ->
 ZeroExecution hashes st rank s values final.
Proof.
 intros WF Stores Run;exact(zero_actual hashes st rank AguaCheckerSourceProgram fuel
  "intern_zero" "zero_find" "zero_push" checker_zero_push_growth s values final WF Stores
  checker_zero_find_lookup checker_zero_push_lookup checker_intern_zero_lookup Run).
Qed.
Theorem intern_nanon_am hashes a rank fuel s values final :
 NWFAt hashes(eNames(arenaStore a))rank -> NameStores(nStoreGraph(eNames(arenaStore a)))(heap s) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_nanon"[]s=Ok(values,final) ->
 internNNode hashes NAnonymous a=ArenaOK(nanonHandle hashes(eNames(arenaStore a)),
  withArenaNames a(nanonAfter hashes(eNames(arenaStore a)))) /\
 NAnonExecution hashes(eNames(arenaStore a))rank s values final.
Proof.
 intros WF Stores Run;exact(nanon_actual_am hashes a rank AguaCheckerSourceProgram fuel
  "intern_nanon" "nanon_find" "nanon_push" checker_nanon_push_growth s values final WF Stores
  checker_nanon_find_lookup checker_nanon_push_lookup checker_intern_nanon_lookup Run).
Qed.
Theorem intern_zero_am hashes a rank fuel s values final :
 LWFAt hashes(eLevels(arenaStore a))rank -> LevelStores(lStoreGraph(eLevels(arenaStore a)))(heap s) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_zero"[]s=Ok(values,final) ->
 internLNode hashes LZeroView a=ArenaOK(zeroHandleTyped hashes(eLevels(arenaStore a)),
  withArenaLevels a(zeroAfterTyped hashes(eLevels(arenaStore a)))) /\
 ZeroExecution hashes(eLevels(arenaStore a))rank s values final.
Proof.
 intros WF Stores Run;exact(zero_actual_am hashes a rank AguaCheckerSourceProgram fuel
  "intern_zero" "zero_find" "zero_push" checker_zero_push_growth s values final WF Stores
  checker_zero_find_lookup checker_zero_push_lookup checker_intern_zero_lookup Run).
Qed.

(** Initial physical relations are derived from the actual initialized
    storage relation and exact empty projections, not assumed anew. These
    are individual initial calls, not an unproved combined CoreS trace. *)
Theorem intern_nanon_initial hashes fuel s values final : EmptyArenaStorage(heap s) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_nanon"[]s=Ok(values,final) ->
 NAnonExecution hashes nStoreEmpty(fun _=>0%nat)s values final.
Proof.
 intros Empty Run;apply intern_nanon with(fuel:=fuel);[apply n_empty_wf_at| |exact Run].
 rewrite n_store_graph_empty;exact(proj1(empty_arena_levels(heap s)Empty)).
Qed.
Theorem intern_zero_initial hashes fuel s values final : EmptyArenaStorage(heap s) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_zero"[]s=Ok(values,final) ->
 ZeroExecution hashes lStoreEmpty(fun _=>0%nat)s values final.
Proof.
 intros Empty Run;apply intern_zero with(fuel:=fuel);[apply l_empty_wf_at| |exact Run].
 rewrite l_store_graph_empty;exact(proj1(proj2(empty_arena_levels(heap s)Empty))).
Qed.
End AguaLTypedNullaryInternLoaded.
Print Assumptions AguaLTypedNullaryInternLoaded.intern_nanon_am.
Print Assumptions AguaLTypedNullaryInternLoaded.intern_zero_am.
Print Assumptions AguaLTypedNullaryInternLoaded.intern_nanon_initial.
Print Assumptions AguaLTypedNullaryInternLoaded.intern_zero_initial.
