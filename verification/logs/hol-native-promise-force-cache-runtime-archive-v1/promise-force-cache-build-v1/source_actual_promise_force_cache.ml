(* Cache retention across literal force commands and final snapshot readback.
   This local trace theorem does not establish native scheduler realization,
   ownership, progress, or the semantic correctness of arbitrary cached bodies. *)
open Con_leche;;
open Source_actual_promise_protocol;;
open Source_actual_promise_force;;
let () = Printf.printf "[SOURCE FORCE CACHE STAGE] SOURCE_FORCE_STEP_CACHE_RETAINS\n%!";;
let SOURCE_FORCE_STEP_CACHE_RETAINS = prove
 (`!n sync command s out k value.
 source_forceStep n sync command s out /\ source_forceCache s k=SOME value ==>
 source_forceCache out k=SOME value`,
  SUBGOAL_THEN
   `!cache:num->source_promise_payload option. !stored newvalue k value.
    cache stored=NONE /\ cache k=SOME value ==>
    source_promiseReplace cache stored(SOME newvalue)k=SOME value`
   (LABEL_TAC "force_cache_insert_keeps") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `k=stored:num` THENL
     [UNDISCH_TAC `(cache:num->source_promise_payload option) k=SOME value` THEN
      ASM_REWRITE_TAC[distinctness "option"];
      ASM_REWRITE_TAC[SOURCE_PROMISE_REPLACE]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o REWRITE_RULE[SOURCE_FORCE_STEP])
   (LABEL_TAC "force_old_cache")) THEN
  ASM_REWRITE_TAC[SOURCE_FORCE_UPDATE;SOURCE_FORCE_CACHE] THEN
  USE_THEN "force_cache_insert_keeps" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;
let () = Printf.printf "[SOURCE FORCE CACHE STAGE] SOURCE_FORCE_RUN_CACHE_RETAINS\n%!";;
let SOURCE_FORCE_RUN_CACHE_RETAINS = prove
 (`!commands n sync s out k value.
 source_forceRun n sync commands s out /\ source_forceCache s k=SOME value ==>
 source_forceCache out k=SOME value`,
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FORCE_RUN] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ACCEPT_TAC);
    MAP_EVERY X_GEN_TAC[`command:source_force_command`;`rest:source_force_command list`] THEN
    DISCH_THEN(LABEL_TAC "force_cache_tail") THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FORCE_RUN] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `mid:source_force_state` STRIP_ASSUME_TAC)
     (LABEL_TAC "force_cache_start")) THEN
    USE_THEN "force_cache_tail" (MP_TAC o
     SPECL[`n:num`;`sync:num->bool`;`mid:source_force_state`;
       `out:source_force_state`;`k:num`;`value:source_promise_payload`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        MATCH_MP_TAC(SPECL[`n:num`;`sync:num->bool`;
          `command:source_force_command`;`s:source_force_state`;
          `mid:source_force_state`;`k:num`;`value:source_promise_payload`]
          SOURCE_FORCE_STEP_CACHE_RETAINS) THEN ASM_REWRITE_TAC[]];
      DISCH_THEN ACCEPT_TAC]]);;
let () = Printf.printf "[SOURCE FORCE CACHE STAGE] SOURCE_FORCE_CACHE_TRACE_FINAL\n%!";;
let SOURCE_FORCE_CACHE_TRACE_FINAL = prove
 (`!prefix n sync before k value rest final.
 source_forceRun n sync prefix source_forceInitial before /\
 source_forceCache before k=SOME value /\ k<n /\
 source_forceRun n sync rest before final ==>
 source_forceCache final k=SOME value /\
 EL k(source_promiseSnapshot n(source_forcePromises final))=value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`prefix:source_force_command list`;`n:num`;`sync:num->bool`;
    `source_forceInitial`;`before:source_force_state`]SOURCE_FORCE_RUN_GOOD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_FORCE_INITIAL_GOOD];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(SPECL[`rest:source_force_command list`;`n:num`;`sync:num->bool`;
    `before:source_force_state`;`final:source_force_state`]SOURCE_FORCE_RUN_GOOD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "force_final_good" o CONJUNCT1)] THEN
  SUBGOAL_THEN `source_forceCache final k=SOME(value:source_promise_payload)`
   (LABEL_TAC "force_final_cache") THENL
   [MATCH_MP_TAC(SPECL[`rest:source_force_command list`;`n:num`;`sync:num->bool`;
      `before:source_force_state`;`final:source_force_state`;`k:num`;
      `value:source_promise_payload`]SOURCE_FORCE_RUN_CACHE_RETAINS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "force_final_cache" ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_promiseRead(source_forcePromises final)k=SOME value`
   ASSUME_TAC THENL
   [USE_THEN "force_final_good" (fun good ->
     USE_THEN "force_final_cache" (fun cached ->
      ACCEPT_TAC(MP
       (SPECL[`k:num`;`value:source_promise_payload`]
        (CONJUNCT1(CONJUNCT2(REWRITE_RULE[SOURCE_FORCE_GOOD]good))))
       cached)));
    ASM_SIMP_TAC[SOURCE_PROMISE_SNAPSHOT;EL_LIST_OF_SEQ]]);;
let source_actual_promise_force_cache_theorems=[
 "SOURCE_FORCE_STEP_CACHE_RETAINS",SOURCE_FORCE_STEP_CACHE_RETAINS;
 "SOURCE_FORCE_RUN_CACHE_RETAINS",SOURCE_FORCE_RUN_CACHE_RETAINS;
 "SOURCE_FORCE_CACHE_TRACE_FINAL",SOURCE_FORCE_CACHE_TRACE_FINAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL FORCE CACHE VERIFIED] %s\n%!" name)source_actual_promise_force_cache_theorems;;
