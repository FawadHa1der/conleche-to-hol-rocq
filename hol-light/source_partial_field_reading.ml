(* Select the very same raw telescope field before and after hole
   restoration, at its actual preceding field values. *)
open Con_leche;;
open Source_partial_spine;;
open Source_partial_reading;;
open Source_closed_field_weakening;;
open Source_free_replacement_spine;;
open Source_closed_field_telescope;;
open Source_variable_context;;
let SOURCE_CLOSED_FIELDS_EL = prove
 (`!fs d k i. i<LENGTH fs ==>
   EL i(source_closedFields d k fs)=source_closeN d(k+i)(EL i fs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH;LT];POP_ASSUM(LABEL_TAC "fields_IH")] THEN
  MAP_EVERY X_GEN_TAC[`d:num`;`k:num`] THEN INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CLOSED_FIELDS;EL;HD;ADD_CLAUSES];
    REWRITE_TAC[LENGTH;LT_SUC;SOURCE_CLOSED_FIELDS;EL;TL;ADD_CLAUSES] THEN DISCH_TAC THEN
    REMOVE_THEN "fields_IH"(MP_TAC o SPECL[`d:num`;`SUC k`;`i:num`]) THEN ASM_REWRITE_TAC[ADD_CLAUSES]]);;
let SOURCE_RAW_TELESCOPE_EL_BOUNDS = prove
 (`!fs ds k i. source_rawTelescopeBounds ds k fs /\ i<LENGTH fs ==>
   source_fvarRange(EL i fs)<=ds /\ source_bvarBound(EL i fs)<=k+i`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH;LT];POP_ASSUM(LABEL_TAC "bounds_IH")] THEN
  MAP_EVERY X_GEN_TAC[`ds:num`;`k:num`] THEN INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_RAW_TELESCOPE_BOUNDS;EL;HD;ADD_CLAUSES] THEN MESON_TAC[];
    REWRITE_TAC[LENGTH;LT_SUC;SOURCE_RAW_TELESCOPE_BOUNDS;EL;TL;ADD_CLAUSES] THEN STRIP_TAC THEN
    REMOVE_THEN "bounds_IH"(MP_TAC o SPECL[`ds:num`;`SUC k`;`i:num`]) THEN ASM_REWRITE_TAC[ADD_CLAUSES]]);;
let SOURCE_PARTIAL_FIELDS_EL_READING = prove
 (`!fs S cval env phi f ds dt rho target i xs.
   source_rawTelescopeBounds ds 0 fs /\ source_partialImages S cval env phi f ds dt rho target /\
   i<LENGTH fs /\ LENGTH xs=i ==>
   interp S cval env(EL i(source_closedFields dt 0(MAP(source_replaceFVars f)fs)))phi(source_consValues xs target)=
   interp S cval env(EL i(source_closedFields ds 0 fs))phi(source_consValues xs rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_CLOSED_FIELDS_EL;LENGTH_MAP;EL_MAP;ADD_CLAUSES] THEN
  MP_TAC(SPECL[`fs:kexpr list`;`ds:num`;`0`;`i:num`]SOURCE_RAW_TELESCOPE_EL_BOUNDS) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`EL i(fs:kexpr list)`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `f:num->kexpr option`;`ds:num`;`dt:num`;`rho:num->V`;`target:num->V`;`xs:V list`]SOURCE_PARTIAL_REPLACEMENT_READING) THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_PARTIAL_CTOR_FIELD_READING = prove
 (`!e n fs body S cval env phi f ds dt rho target i xs.
   source_stripPis n e=SOME(fs,body) /\ source_fvarRange e<=ds /\ source_bvarBound e=0 /\
   source_partialImages S cval env phi f ds dt rho target /\ i<n /\ LENGTH xs=i ==>
   interp S cval env(EL i(source_readCtorFields dt n(source_replaceFVars f e)))phi(source_consValues xs target)=
   interp S cval env(EL i(source_readCtorFields ds n e))phi(source_consValues xs rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_mkPis fs body=e /\ LENGTH(fs:kexpr list)=n` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STRIP_PIS_REBUILD];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawTelescopeBounds ds 0 fs` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_MK_PIS_FIELD_BOUNDS THEN EXISTS_TAC `body:kexpr` THEN ASM_REWRITE_TAC[LE_REFL];ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis fs body=e`);GSYM(ASSUME `LENGTH(fs:kexpr list)=n`)] THEN
  REWRITE_TAC[SOURCE_REPLACE_FVARS_MK_PIS;SOURCE_READ_CTOR_MK_PIS] THEN
  SUBGOAL_THEN `LENGTH(fs:kexpr list)=LENGTH(MAP(source_replaceFVars f)fs)` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  ONCE_REWRITE_TAC[ASSUME `LENGTH(fs:kexpr list)=LENGTH(MAP(source_replaceFVars f)fs)`] THEN
  REWRITE_TAC[SOURCE_READ_CTOR_MK_PIS;LENGTH_MAP] THEN
  MATCH_MP_TAC SOURCE_PARTIAL_FIELDS_EL_READING THEN ASM_REWRITE_TAC[]);;
let source_partial_field_reading_theorems=[
 "SOURCE_CLOSED_FIELDS_EL",SOURCE_CLOSED_FIELDS_EL;
 "SOURCE_RAW_TELESCOPE_EL_BOUNDS",SOURCE_RAW_TELESCOPE_EL_BOUNDS;
 "SOURCE_PARTIAL_FIELDS_EL_READING",SOURCE_PARTIAL_FIELDS_EL_READING;
 "SOURCE_PARTIAL_CTOR_FIELD_READING",SOURCE_PARTIAL_CTOR_FIELD_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PARTIAL FIELD READING VERIFIED] %s\n%!" name)source_partial_field_reading_theorems;;
