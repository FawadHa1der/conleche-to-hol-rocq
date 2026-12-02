(* Whole-table insertion transfers old entry typing to the enlarged table.
   Each new entry must separately be typed in the actual installed environment;
   that obligation is not supplied by constant-store preservation. *)
open Con_leche;;
open Source_projection_types;;
open Source_table_records;;
open Source_table_field_laws;;
open Source_table_graded_transfer;;
let SOURCE_TYPE_ENTRY_LAW = new_definition
 `source_typeEntryLaw S cval env sn i entry <=>
   !phi us ps major rho. LENGTH us=LENGTH(source_pe_levelparams entry) /\
   LENGTH ps=source_pe_numparams entry /\ source_entryFireOk entry us /\
   spine_slots S(source_projectionHead S cval env phi sn us)ps /\
   st_IsTy S(spine_apps S(source_projectionHead S cval env phi sn us)ps) /\
   st_mem S major(spine_apps S(source_projectionHead S cval env phi sn us)ps) ==>
   GradedDenoted S cval env(source_projectionBody entry us)phi(source_projectionBodyRho ps major rho) /\
   st_IsTy S(interp S cval env(source_projectionBody entry us)phi(source_projectionBodyRho ps major rho)) /\
   st_mem S(st_field S(SUC i)major)
    (interp S cval env(source_projectionBody entry us)phi(source_projectionBodyRho ps major rho))`;;
let SOURCE_PROJECTION_TYPES_ENTRIES = prove
 (`!S cval env. source_projectionTypes S cval env <=>
   !sn i entry. Env_findProj env sn i=SOME entry ==>
    source_typeEntryLaw S cval env sn i entry`,
  REWRITE_TAC[SOURCE_PROJECTION_TYPES;SOURCE_TYPE_ENTRY_LAW]);;
let SOURCE_TYPE_ENTRY_TABLE_GROWTH = prove
 (`!S cval env out sn i entry.
   env_consts out=env_consts env /\
   (!tn j. (?old. Env_findProj env tn j=SOME old) ==>
           ?installed. Env_findProj out tn j=SOME installed) /\
   source_typeEntryLaw S cval env sn i entry ==>
   source_typeEntryLaw S cval out sn i entry`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_typeEntryLaw S cval env sn i entry` THEN
  REWRITE_TAC[SOURCE_TYPE_ENTRY_LAW] THEN
  ASM_SIMP_TAC[SOURCE_PROJECTION_HEAD_CONSTS;SOURCE_INTERP_SAME_CONSTANTS] THEN
  ASM_MESON_TAC[SOURCE_GRADED_TABLE_GROWTH]);;
let SOURCE_FULL_ADD_TABLE_TYPES = prove
 (`!S cval fe tbl.
   source_projectionTypes S cval(source_flattenEnv fe) /\
   (!i. i<source_tableNumFields tbl ==>
    source_typeEntryLaw S cval(source_flattenEnv(source_fullAddTable tbl fe))
      (source_tableStruct tbl)i(source_tableEntry tbl i)) ==>
   source_projectionTypes S cval(source_flattenEnv(source_fullAddTable tbl fe))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROJECTION_TYPES_ENTRIES] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC[`sn:kname`;`i:num`;`entry:proj_entry`] THEN
  REWRITE_TAC[SOURCE_FULL_ADD_TABLE_FIELD_LOOKUP] THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[injectivity "option"] THEN STRIP_TAC THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_TYPE_ENTRY_TABLE_GROWTH THEN
    EXISTS_TAC `source_flattenEnv fe` THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SOURCE_FLATTEN_ENV;SOURCE_FULL_ADD_TABLE;SOURCE_FULL_CONSTS;env_consts];
      MAP_EVERY X_GEN_TAC[`tn:kname`;`j:num`] THEN
      REWRITE_TAC[SOURCE_FULL_ADD_TABLE_FIELD_LOOKUP] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ASM_MESON_TAC[]]]);;
let source_table_type_laws_theorems=[
 "SOURCE_PROJECTION_TYPES_ENTRIES",SOURCE_PROJECTION_TYPES_ENTRIES;
 "SOURCE_TYPE_ENTRY_TABLE_GROWTH",SOURCE_TYPE_ENTRY_TABLE_GROWTH;
 "SOURCE_FULL_ADD_TABLE_TYPES",SOURCE_FULL_ADD_TABLE_TYPES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TABLE TYPE LAWS VERIFIED] %s\n%!" name)source_table_type_laws_theorems;;
