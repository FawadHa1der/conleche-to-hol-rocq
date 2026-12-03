(* Historical name and table invariants are recovered from actual declaration
   history and the actual former pass. Native certificates are the already
   constructed static state facts, not an arbitrary resolution callback. *)
open Con_leche;;
open Source_resolution_fold_services;;
open Source_resolution_block_store;;
open Source_resolution_stored;;
open Source_resolution_table_fold;;
open Source_resolution_table_store;;
open Source_resolution_eta_fold;;
open Source_resolution_eta_block;;
open Source_resolution_eta_guards;;
open Source_resolution_native;;
open Source_resolution_knot;;
open Source_full_table_names;;
open Source_table_names;;
open Source_table_ctor_retention;;
open Source_block_retention;;
open Source_full_invariant;;
open Source_table_invariant;;
let SOURCE_ACCEPTED_PASS_SUPPORT_METADATA = prove
 (`!ds r pins fe cr p isRec q.
   source_checkFullFold r pins source_fullEmpty ds=INR fe /\
   source_checkBlockPass cr fe p isRec=INR q ==>
   source_storedResolved(source_flattenEnv fe)(source_flattenEnv fe) /\
   source_storedResolved(source_flattenEnv(source_passEnv q))(source_flattenEnv(source_passEnv q)) /\
   source_projectionNames(source_flattenEnv(source_passEnv q)) /\
   source_resolutionProjections(source_flattenEnv(source_passEnv q))(source_flattenEnv(source_passEnv q)) /\
   source_resolutionInstalledHeads(source_flattenEnv(source_passEnv q))(source_flattenEnv(source_passEnv q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_storedResolved(source_flattenEnv fe)(source_flattenEnv fe)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ds:kdeclaration list`;`r:source_calls`;`pins:nat_pin_set list`;`fe:source_full_env`]
     SOURCE_ACCEPTED_FOLD_RESOLUTION_METADATA) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;SIMP_TAC[]];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_PASS_STORED_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`cr:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SOURCE_FULL_PROJECTION_NAMES THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_BLOCK_PASS_WF THEN MAP_EVERY EXISTS_TAC
       [`cr:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_FULL_FOLD_WF;SOURCE_FULL_EMPTY_TABLES_WF];FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC SOURCE_BLOCK_PASS_TABLE_CTORS THEN MAP_EVERY EXISTS_TAC
       [`cr:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_FULL_FOLD_TABLE_CTORS;SOURCE_FULL_EMPTY_TABLE_CTORS];FIRST_ASSUM ACCEPT_TAC]];
    MATCH_MP_TAC SOURCE_FULL_PROJECTION_RESOLVED THEN MATCH_MP_TAC SOURCE_BLOCK_PASS_TABLES_RESOLVED THEN
    MAP_EVERY EXISTS_TAC[`cr:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_FULL_FOLD_TABLES_RESOLVED;SOURCE_FULL_EMPTY_TABLES_RESOLVED];FIRST_ASSUM ACCEPT_TAC];
    MATCH_MP_TAC SOURCE_STORED_ETA_INSTALLED_HEADS THEN MATCH_MP_TAC SOURCE_BLOCK_PASS_STORED_ETA THEN
    MAP_EVERY EXISTS_TAC[`cr:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_ACCEPTED_FOLD_STORED_ETA];FIRST_ASSUM ACCEPT_TAC]]);;
let SOURCE_ACCEPTED_PASS_RESOLUTION_CORE = prove
 (`!ds r pins fe cr p isRec q S cval mode.
   source_checkFullFold r pins source_fullEmpty ds=INR fe /\
   source_checkBlockPass cr fe p isRec=INR q /\
   source_natCertified S cval(source_flattenEnv(source_passEnv q)) /\
   source_wfCertified S cval(source_flattenEnv(source_passEnv q)) ==>
   source_resolutionCalls(source_flattenEnv(source_passEnv q))(source_flattenEnv(source_passEnv q))(source_core mode)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ds:kdeclaration list`;`r:source_calls`;`pins:nat_pin_set list`;`fe:source_full_env`;
   `cr:source_calls`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]SOURCE_ACCEPTED_PASS_SUPPORT_METADATA) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`source_flattenEnv(source_passEnv q)`;`source_flattenEnv(source_passEnv q)`]
   SOURCE_STORED_RESOLVED_SERVICES) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MATCH_MP_TAC SOURCE_RESOLUTION_CORE THEN REWRITE_TAC[SOURCE_RESOLUTION_STORED] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC SOURCE_NATIVE_CERTIFIED_RESOLUTION THEN MAP_EVERY EXISTS_TAC[`S:st_ops`;`cval:kname->(kname->num)->V`] THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_pass_support_services_theorems=[
 "SOURCE_ACCEPTED_PASS_SUPPORT_METADATA",SOURCE_ACCEPTED_PASS_SUPPORT_METADATA;
 "SOURCE_ACCEPTED_PASS_RESOLUTION_CORE",SOURCE_ACCEPTED_PASS_RESOLUTION_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PASS SUPPORT SERVICES VERIFIED] %s\n%!" name)source_pass_support_services_theorems;;
