(* Projection recovers every fitted index vector, including Prop: its
   fitted domains force all coordinates to the single proof point. *)
open Con_leche;;
open Source_field_towers;;
let SOURCE_ZERO_FIELD_VALUES = prove
 (`!fs S cval env phi rho xs. SetTheory S /\ source_fieldBounds S cval env phi rho 0 fs /\
   source_spineFit S cval env phi rho fs xs ==> xs=REPLICATE(LENGTH fs)(st_pt S)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_SPINE_FIT;LENGTH;REPLICATE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;SOURCE_FIELD_BOUNDS;LENGTH;REPLICATE;CONS_11] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ST_MEM_TG_ZERO];FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let SOURCE_FITTED_INDEX_PROJECTION = prove
 (`!S cval env phi rho w fs xs. SetTheory S /\ source_fieldBounds S cval env phi rho w fs /\
   source_spineFit S cval env phi rho fs xs ==>
   source_projList S(LENGTH fs)(source_tupW S w xs)=xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(xs:V list)=LENGTH(fs:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_TUP_W] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[SOURCE_PROJ_LIST_POINT] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC SOURCE_ZERO_FIELD_VALUES THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[SOURCE_PROJ_LIST_TOWER]]);;
let source_fitted_index_projection_theorems=[
 "SOURCE_ZERO_FIELD_VALUES",SOURCE_ZERO_FIELD_VALUES;
 "SOURCE_FITTED_INDEX_PROJECTION",SOURCE_FITTED_INDEX_PROJECTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED INDEX PROJECTION VERIFIED] %s\n%!" name)source_fitted_index_projection_theorems;;
