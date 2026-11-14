(* Projection field laws survive exact whole-table insertion. This includes
   zero-field tables and the flattened first-match lookup behavior. *)
open Con_leche;;
open Source_projection_fields;;
open Source_table_flatten;;
let SOURCE_FIELD_ENTRY_LAW = new_definition
 `source_fieldEntryLaw S cval env i entry <=>
   !phi us xs. LENGTH us=LENGTH(source_pe_levelparams entry) /\
   LENGTH xs=source_pe_numparams entry+source_pe_numfields entry /\ i<source_pe_numfields entry /\
   source_entryFireOk entry us /\ spine_slots S(source_projectionHead S cval env phi(source_pe_ctor entry)us)xs /\
   ~(st_field S(SUC i)(spine_apps S(source_projectionHead S cval env phi(source_pe_ctor entry)us)xs)=st_pt S) ==>
   st_field S(SUC i)(spine_apps S(source_projectionHead S cval env phi(source_pe_ctor entry)us)xs)=
    EL(source_pe_numparams entry+i)xs`;;
let SOURCE_PROJECTION_FIELDS_ENTRIES = prove
 (`!S cval env. source_projectionFields S cval env <=>
   !sn i entry. Env_findProj env sn i=SOME entry ==> source_fieldEntryLaw S cval env i entry`,
  REWRITE_TAC[SOURCE_PROJECTION_FIELDS;SOURCE_FIELD_ENTRY_LAW]);;
let SOURCE_PROJECTION_HEAD_CONSTS = prove
 (`!S cval env out phi n us. env_consts out=env_consts env ==>
   source_projectionHead S cval out phi n us=source_projectionHead S cval env phi n us`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_PROJECTION_HEAD;interp;ENV_FIND] THEN ASM_REWRITE_TAC[]);;
let SOURCE_FIELD_ENTRY_CONSTS = prove
 (`!S cval env out i entry. env_consts out=env_consts env ==>
   (source_fieldEntryLaw S cval out i entry <=> source_fieldEntryLaw S cval env i entry)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_FIELD_ENTRY_LAW] THEN
  ASM_SIMP_TAC[SOURCE_PROJECTION_HEAD_CONSTS]);;
let SOURCE_FULL_ADD_TABLE_FIELD_LOOKUP = prove
 (`!tbl fe sn i. Env_findProj(source_flattenEnv(source_fullAddTable tbl fe))sn i=
   if sn=source_tableStruct tbl /\ i<source_tableNumFields tbl then SOME(source_tableEntry tbl i)
   else Env_findProj(source_flattenEnv fe)sn i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FLATTEN_ENV;SOURCE_FULL_ADD_TABLE;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES;
    ENV_FINDPROJ;env_tables;SOURCE_FLATTEN_TABLES_CONS;SOURCE_FIND_PROJ_APPEND_EXACT;SOURCE_TABLE_ENTRIES_FIND_PROJ] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_FULL_ADD_TABLE_FIELDS = prove
 (`!S cval fe tbl. source_projectionFields S cval(source_flattenEnv fe) /\
   (!i. i<source_tableNumFields tbl ==> source_fieldEntryLaw S cval(source_flattenEnv fe)i(source_tableEntry tbl i)) ==>
   source_projectionFields S cval(source_flattenEnv(source_fullAddTable tbl fe))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROJECTION_FIELDS_ENTRIES] THEN STRIP_TAC THEN
  SUBGOAL_THEN `env_consts(source_flattenEnv(source_fullAddTable tbl fe))=env_consts(source_flattenEnv fe)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_FLATTEN_ENV;SOURCE_FULL_ADD_TABLE;SOURCE_FULL_CONSTS;env_consts];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`sn:kname`;`i:num`;`entry:proj_entry`] THEN
  SUBGOAL_THEN `(source_fieldEntryLaw S cval(source_flattenEnv(source_fullAddTable tbl fe))i entry <=>
    source_fieldEntryLaw S cval(source_flattenEnv fe)i entry)` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_FIELD_ENTRY_CONSTS THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FULL_ADD_TABLE_FIELD_LOOKUP] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[injectivity "option"] THEN DISCH_TAC THEN ASM_MESON_TAC[]);;
let source_table_field_laws_theorems=[
 "SOURCE_PROJECTION_FIELDS_ENTRIES",SOURCE_PROJECTION_FIELDS_ENTRIES;
 "SOURCE_PROJECTION_HEAD_CONSTS",SOURCE_PROJECTION_HEAD_CONSTS;
 "SOURCE_FIELD_ENTRY_CONSTS",SOURCE_FIELD_ENTRY_CONSTS;
 "SOURCE_FULL_ADD_TABLE_FIELD_LOOKUP",SOURCE_FULL_ADD_TABLE_FIELD_LOOKUP;
 "SOURCE_FULL_ADD_TABLE_FIELDS",SOURCE_FULL_ADD_TABLE_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE TABLE FIELD LAWS VERIFIED] %s\n%!" name)source_table_field_laws_theorems;;
