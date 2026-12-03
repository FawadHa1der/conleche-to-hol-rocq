(* Model.InstallRun's forward reconstruction at the mixed-fuel phase-A
   boundary. Each actual pending check runs from an empty cache at the
   final index restricted to its recorded prefix. Earlier complete
   declarations derive the syntax needed by the next concrete knot.
   Production cached phase A must still supply the pure install witnesses;
   this theorem does not replace that outstanding operational refinement. *)
open Con_leche;;
open Source_actual_cached_pending;;
open Source_cached_invariant;;
open Source_fueled_run;;
open Source_fueled_split;;
open Source_fueled_scopes;;
open Source_indexed_env;;
open Source_indexed_push_chain;;
open Source_indexed_full_chain;;
open Source_full_name_preservation;;
open Source_split_checks;;
open Source_split_install;;
open Source_split_trace;;
open Source_split_completion;;
open Source_split_refinement;;
open Source_split_run_prefix;;
open Source_table_records;;
open Source_inference;;
open Source_lambda;;
open Source_declaration_checks;;
let SOURCE_ACTUAL_GROUP_CHECKED_RETAIN = prove
 (`!fuel mode exclusive key fe before after.
   source_splitPendingExtends before after /\
   ALL(source_actualGroupChecked fuel mode exclusive key fe)after ==>
   ALL(source_actualGroupChecked fuel mode exclusive key fe)before`,
  REWRITE_TAC[SOURCE_SPLIT_PENDING_EXTENDS] THEN MESON_TAC[ALL_APPEND]);;
let SOURCE_ACTUAL_CACHED_SPLIT_STEP_COMPLETE = prove
 (`!decl checkFuel mode installFuel exclusive key pins i before pending after pending' final.
   source_fueledPrefixShape before /\ source_fullNamesUnique before /\
   source_indexedPushChain before(source_indexedMake final) /\
   source_splitInstallStep(source_pureKnot mode installFuel)pins i before pending decl=INR(after,pending') /\
   ALL(source_actualGroupChecked checkFuel mode exclusive key(source_indexedMake final))pending' ==>
   ?originalFuel.source_checkFullDecl(source_pureKnot mode originalFuel)pins before decl=INR after`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_SPLIT_INSTALL_STEP] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_SPLIT_INSTALL_GUARDS;SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_RECORDED_CHECK;SOURCE_SPLIT_HEADER_RUN;SOURCE_SPLIT_VALUE_RUN;
    SOURCE_SPLIT_DEFINITION_COMPLETE;SOURCE_SPLIT_OPAQUE_COMPLETE;SOURCE_SPLIT_THEOREM_COMPLETE]);;
let SOURCE_ACTUAL_CACHED_SPLIT_WALK = prove
 (`!ds checkFuel mode exclusive key pins i before pending j final finalPending.
   source_fueledPrefixShape before /\ source_fullNamesUnique before /\
   source_fueledSplitRun mode pins ds(i,before,pending)(j,final,finalPending) /\
   ALL(source_actualGroupChecked checkFuel mode exclusive key(source_indexedMake final))finalPending ==>
   source_fueledRun mode pins ds before final`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_FUELED_SPLIT_NIL;SOURCE_FUELED_RUN_NIL;PAIR_EQ] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_fueledSplitRun mode pins(CONS h t)(i,before,pending)(j,final,finalPending)`) THEN
  REWRITE_TAC[SOURCE_FUELED_SPLIT_CONS] THEN
  DISCH_THEN(X_CHOOSE_THEN `installFuel:num`
   (X_CHOOSE_THEN `mid:num#source_full_env#source_split_pending list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_fullTablesWF before /\
   source_fullTablesWF(FST(SND(mid:num#source_full_env#source_split_pending list)))`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FUELED_PREFIX_SHAPE;SOURCE_SPLIT_DECL_FRAME;PAIR];ALL_TAC] THEN
  SUBGOAL_THEN `source_indexedPushChain before(source_indexedMake final)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_FUELED_SPLIT_CHAIN];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_actualGroupChecked checkFuel mode exclusive key(source_indexedMake final))
    (SND(SND(mid:num#source_full_env#source_split_pending list)))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FUELED_SPLIT_FRAME;SOURCE_ACTUAL_GROUP_CHECKED_RETAIN;PAIR];ALL_TAC] THEN
  SUBGOAL_THEN `?originalFuel.source_checkFullDecl(source_pureKnot mode originalFuel)pins before h=
    INR(FST(SND(mid:num#source_full_env#source_split_pending list)))`
    (X_CHOOSE_TAC `originalFuel:num`) THENL
   [ASM_MESON_TAC[SOURCE_SPLIT_DECL_BODY;SOURCE_ACTUAL_CACHED_SPLIT_STEP_COMPLETE;PAIR];ALL_TAC] THEN
  SUBGOAL_THEN `source_fueledPrefixShape(FST(SND(mid:num#source_full_env#source_split_pending list))) /\
    source_fullNamesUnique(FST(SND(mid:num#source_full_env#source_split_pending list)))`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FUELED_PREFIX_STEP;SOURCE_FULL_NAMES_DECLARATION];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FUELED_RUN_CONS] THEN EXISTS_TAC `originalFuel:num` THEN
  EXISTS_TAC `FST(SND(mid:num#source_full_env#source_split_pending list))` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`checkFuel:num`;`mode:source_mode`;`exclusive:kexpr->bool`;
    `key:kexpr->num->num`;`pins:nat_pin_set list`;
    `FST(mid:num#source_full_env#source_split_pending list)`;
    `FST(SND(mid:num#source_full_env#source_split_pending list))`;
    `SND(SND(mid:num#source_full_env#source_split_pending list))`;
    `j:num`;`final:source_full_env`;`finalPending:source_split_pending list`]) THEN
  ASM_REWRITE_TAC[PAIR]);;
let SOURCE_ACTUAL_CACHED_SPLIT_EMPTY = prove
 (`!checkFuel mode exclusive key pins ds j final finalPending.
   source_fueledSplitRun mode pins ds(0,source_fullEmpty,[])(j,final,finalPending) /\
   ALL(source_actualGroupChecked checkFuel mode exclusive key(source_indexedMake final))finalPending ==>
   source_fueledRun mode pins ds source_fullEmpty final`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`ds:kdeclaration list`;`checkFuel:num`;`mode:source_mode`;
    `exclusive:kexpr->bool`;`key:kexpr->num->num`;`pins:nat_pin_set list`;
    `0`;`source_fullEmpty`;`[]:source_split_pending list`;`j:num`;
    `final:source_full_env`;`finalPending:source_split_pending list`] SOURCE_ACTUAL_CACHED_SPLIT_WALK) THEN
  ASM_REWRITE_TAC[SOURCE_FUELED_PREFIX_EMPTY;SOURCE_FULL_NAMES_UNIQUE;
    SOURCE_FULL_EMPTY;SOURCE_FULL_CONSTS;MAP;SOURCE_NAME_NODUP]);;
let source_actual_cached_split_walk_theorems=[
 "SOURCE_ACTUAL_GROUP_CHECKED_RETAIN",SOURCE_ACTUAL_GROUP_CHECKED_RETAIN;
 "SOURCE_ACTUAL_CACHED_SPLIT_STEP_COMPLETE",SOURCE_ACTUAL_CACHED_SPLIT_STEP_COMPLETE;
 "SOURCE_ACTUAL_CACHED_SPLIT_WALK",SOURCE_ACTUAL_CACHED_SPLIT_WALK;
 "SOURCE_ACTUAL_CACHED_SPLIT_EMPTY",SOURCE_ACTUAL_CACHED_SPLIT_EMPTY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED SPLIT WALK VERIFIED] %s\n%!" name)source_actual_cached_split_walk_theorems;;
