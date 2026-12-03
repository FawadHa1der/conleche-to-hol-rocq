(* Installed.checkPending at the literal restricted indexed environment.
   Its six-slot core is concrete and its bound is arbitrary. The final
   theorem derives original fuel from the accepted prefix's syntax and
   the actual fresh-push chain; it has no recursive simulation callback. *)
open Con_leche;;
open Source_actual_cached_knot;;
open Source_cached_pending_composition;;
open Source_cached_invariant;;
open Source_cached_control;;
open Source_indexed_env;;
open Source_indexed_push_chain;;
open Source_indexed_lookup_v2;;
open Source_full_name_preservation;;
open Source_fueled_scopes;;
open Source_fueled_split;;
open Source_split_checks;;
open Source_split_install;;
open Source_split_view;;
open Source_split_geometry;;
open Source_split_table_fresh;;
open Source_split_run_prefix;;
open Source_table_records;;
open Source_table_flatten;;
let SOURCE_ACTUAL_CACHED_CHECK_PENDING = new_definition
 `source_actualCachedCheckPending fuel mode exclusive key fe pc=
   let view=source_indexedRestrict fe(source_splitPendingVis pc) in
   let group=source_splitPendingGroup pc in
   source_cachedPendingFlushed(source_actualCachedKnot fuel mode view)exclusive key view
    (source_splitGroupKind group)(source_splitGroupCv group)(source_splitGroupValue group)`;;
let SOURCE_ACTUAL_CACHED_PENDING_RUN = prove
 (`!fuel mode env exclusive key fe kind cv value st unit next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedResidue st /\ source_splitInstallHeader env cv=INR T /\
   (~(kind=SourceSplitThm) ==> source_splitInstallValue env cv value=INR T) /\
   source_cachedPendingFlushed(source_actualCachedKnot fuel mode fe)exclusive key fe kind cv value st=
    INR(unit,next) ==>
   unit=T /\ source_cachedOK mode env next /\ source_cachedResidue next /\
   ?originalFuel.source_splitCheckGroup(source_pureKnot mode originalFuel)env
    (SourceSplitGroup kind cv value)=INR T`,
  MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;
    SOURCE_CACHED_PENDING_FLUSH_FROM_RECURSIVE_CALLS]);;
let SOURCE_ACTUAL_CACHED_PENDING_PREFIX = prove
 (`!fuel mode exclusive key before fe kind cv value pos st unit next.
   source_fueledPrefixShape before /\ source_fullNamesUnique before /\
   source_indexedPushChain before fe /\ source_cachedResidue st /\
   source_splitInstallHeader(source_flattenEnv before)cv=INR T /\
   (~(kind=SourceSplitThm) ==> source_splitInstallValue(source_flattenEnv before)cv value=INR T) /\
   source_actualCachedCheckPending fuel mode exclusive key fe
    (SourceSplitPending(SourceSplitGroup kind cv value)pos(LENGTH(source_fullConsts before)))st=
     INR(unit,next) ==>
   unit=T /\ source_cachedOK mode(source_flattenEnv before)next /\ source_cachedResidue next /\
   (?originalFuel.source_splitCheckGroup(source_pureKnot mode originalFuel)(source_flattenEnv before)
      (SourceSplitGroup kind cv value)=INR T) /\
   source_fueledPendingChecked mode(source_indexedEnv fe)
    (SourceSplitPending(SourceSplitGroup kind cv value)pos(LENGTH(source_fullConsts before)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fullTablesWF before /\
   source_nameNodup(MAP ci_name(source_fullConsts before))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FUELED_PREFIX_SHAPE;SOURCE_FULL_NAMES_UNIQUE];ALL_TAC] THEN
  SUBGOAL_THEN
   `(!name.source_indexedFind(source_indexedRestrict fe(LENGTH(source_fullConsts before)))name=
     Env_find(source_flattenEnv before)name) /\
    (!name field.source_indexedFindProj(source_indexedRestrict fe(LENGTH(source_fullConsts before)))name field=
     Env_findProj(source_flattenEnv before)name field)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_CHAIN_PREFIX;SOURCE_FLATTEN_FIND;
     SOURCE_FULL_PROJECTION_REFINEMENT];ALL_TAC] THEN
  SUBGOAL_THEN `source_splitView(source_indexedEnv fe)(LENGTH(source_fullConsts before))=before`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_PUSH_CHAIN;SOURCE_SPLIT_EXTENDS;SOURCE_SPLIT_FULL_TAIL;
     SOURCE_SPLIT_TABLE_TAIL;SOURCE_SPLIT_PREFIX_EXACT];ALL_TAC] THEN
  SUBGOAL_THEN `unit=T /\ source_cachedOK mode(source_flattenEnv before)next /\
   source_cachedResidue next /\
   ?originalFuel.source_splitCheckGroup(source_pureKnot mode originalFuel)(source_flattenEnv before)
     (SourceSplitGroup kind cv value)=INR T` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL[`fuel:num`;`mode:source_mode`;`source_flattenEnv before`;
      `exclusive:kexpr->bool`;`key:kexpr->num->num`;
      `source_indexedRestrict fe(LENGTH(source_fullConsts before))`;
      `kind:source_split_kind`;`cv:constant_val`;`value:kexpr`;`st:source_cached_state`;
      `unit:bool`;`next:source_cached_state`] SOURCE_ACTUAL_CACHED_PENDING_RUN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `source_envScoped(source_flattenEnv before) /\
       source_rulesScoped(source_flattenEnv before) /\ source_ruleRhsScoped(source_flattenEnv before) /\
       source_projectionScoped(source_flattenEnv before)` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[SOURCE_FUELED_PREFIX_SCOPES];ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `source_actualCachedCheckPending fuel mode exclusive key fe
       (SourceSplitPending(SourceSplitGroup kind cv value)pos(LENGTH(source_fullConsts before)))st=
        INR(unit,next)` THEN
      REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_PENDING;SOURCE_SPLIT_PENDING_VIS;
       SOURCE_SPLIT_PENDING_GROUP;SOURCE_SPLIT_GROUP_KIND;SOURCE_SPLIT_GROUP_CV;
       SOURCE_SPLIT_GROUP_VALUE;LET_DEF;LET_END_DEF];
      MESON_TAC[]];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_FUELED_PENDING_CHECKED;SOURCE_SPLIT_CHECK_PENDING;
    SOURCE_SPLIT_PENDING_VIS;SOURCE_SPLIT_PENDING_GROUP] THEN ASM_MESON_TAC[]);;
let SOURCE_ACTUAL_GROUP_CHECKED = new_definition
 `source_actualGroupChecked fuel mode exclusive key fe pc <=>
   ?next.source_actualCachedCheckPending fuel mode exclusive key fe pc source_cachedEmpty=INR(T,next)`;;
let SOURCE_ACTUAL_CACHED_RECORDED_CHECK = prove
 (`!fuel mode exclusive key before fe kind cv value pos pending.
   source_fueledPrefixShape before /\ source_fullNamesUnique before /\
   source_indexedPushChain before fe /\
   source_splitInstallHeader(source_flattenEnv before)cv=INR T /\
   (~(kind=SourceSplitThm) ==> source_splitInstallValue(source_flattenEnv before)cv value=INR T) /\
   ALL(source_actualGroupChecked fuel mode exclusive key fe)
     (source_splitRecord kind cv value pos before pending) ==>
   ?originalFuel.source_splitCheckGroup(source_pureKnot mode originalFuel)(source_flattenEnv before)
    (SourceSplitGroup kind cv value)=INR T`,
  REWRITE_TAC[SOURCE_SPLIT_RECORD;ALL_APPEND;ALL;SOURCE_ACTUAL_GROUP_CHECKED] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_PENDING_PREFIX;SOURCE_CACHED_EMPTY_RESIDUE]);;
let source_actual_cached_pending_theorems=[
 "SOURCE_ACTUAL_CACHED_PENDING_RUN",SOURCE_ACTUAL_CACHED_PENDING_RUN;
 "SOURCE_ACTUAL_CACHED_PENDING_PREFIX",SOURCE_ACTUAL_CACHED_PENDING_PREFIX;
 "SOURCE_ACTUAL_CACHED_RECORDED_CHECK",SOURCE_ACTUAL_CACHED_RECORDED_CHECK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED PENDING VERIFIED] %s\n%!" name)source_actual_cached_pending_theorems;;
