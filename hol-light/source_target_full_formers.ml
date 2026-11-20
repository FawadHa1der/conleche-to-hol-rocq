(* The concrete comparison frame stores the full named former values,
   exactly as the executed targetHoles enumeration expects. *)
open Con_leche;;
open Source_target_abs_reading;;
open Source_projected_member_metadata;;
open Source_crest_parameters;;
open Source_reading_lift;;
let SOURCE_TARGET_FORMER_VALUES = new_definition
 `source_targetFormerValues S cval env phi us (names:kname list)=
   MAP(\n. interp S cval env(EConst n us)phi(\i. st_empty S))names`;;
let SOURCE_TARGET_HOLE_AT = prove
 (`!tys np i fallback. i<LENGTH tys ==>
   source_getDefault(source_targetHoles tys np)i fallback=
    EFVar(np+i)(source_getDefault tys i(EBVar 0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_TARGET_HOLES;SOURCE_GET_DEFAULT;LENGTH_MAP;LENGTH_LIST_OF_SEQ;EL_MAP;EL_LIST_OF_SEQ;I_THM]);;
let SOURCE_TARGET_FULL_FORMER_IMAGES = prove
 (`!names us tys np S cval env phi rho. LENGTH tys=LENGTH names ==>
   source_targetAbsImages names us(source_targetHoles tys np)S cval env phi
    (source_consValues(source_targetFormerValues S cval env phi us names)rho)(np+LENGTH tys)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_TARGET_ABS_IMAGES] THEN
  MAP_EVERY X_GEN_TAC[`n:kname`;`i:num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `i<LENGTH(names:kname list) /\ EL i names=n` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`names:kname list`;`n:kname`;`i:num`]SOURCE_FIND_INDEX_NTH) THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_TARGET_HOLE_AT;SOURCE_BVARBOUND;SOURCE_READ_AT;SOURCE_CLOSEN;interp] THEN
  SUBGOAL_THEN `(np+LENGTH(names:kname list))-1-(np+i)=LENGTH names-1-i` SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[GSYM SOURCE_SUB_ASSOC] THEN
    ASM_SIMP_TAC[SOURCE_OFFSET_ADD;ADD_SUB];ALL_TAC] THEN
  MP_TAC(SPECL[`source_targetFormerValues S cval env phi us names`;`rho:num->V`;`i:num`]SOURCE_CONS_VALUES_INDEX) THEN
  ASM_SIMP_TAC[SOURCE_TARGET_FORMER_VALUES;LENGTH_MAP;EL_MAP;interp;ADD_CLAUSES]);;
let SOURCE_TARGET_FULL_FORMERS_READ = prove
 (`!e names us tys np S cval env phi rho.
   LENGTH tys=LENGTH names /\ source_fvarRange e<=np /\ source_bvarBound e=0 ==>
   interp S cval env(source_readAt(np+LENGTH tys)(source_targetAbs names us(source_targetHoles tys np)e))phi
    (source_consValues(source_targetFormerValues S cval env phi us names)rho)=
    interp S cval env(source_readAt np e)phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`e:kexpr`;`names:kname list`;`us:klevel list`;`source_targetHoles tys np`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `source_consValues(source_targetFormerValues S cval env phi us names)rho`;`np+LENGTH(tys:kexpr list)`]
    SOURCE_TARGET_ABS_READ_AT) THEN
  ANTS_TAC THENL [MATCH_MP_TAC SOURCE_TARGET_FULL_FORMER_IMAGES THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL[`np:num`;`e:kexpr`;`source_targetFormerValues S cval env phi us names`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_BOUNDS_LIFT_READ) THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_FORMER_VALUES;LENGTH_MAP]);;
let source_target_full_formers_theorems=[
 "SOURCE_TARGET_HOLE_AT",SOURCE_TARGET_HOLE_AT;
 "SOURCE_TARGET_FULL_FORMER_IMAGES",SOURCE_TARGET_FULL_FORMER_IMAGES;
 "SOURCE_TARGET_FULL_FORMERS_READ",SOURCE_TARGET_FULL_FORMERS_READ];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TARGET FULL FORMERS VERIFIED] %s\n%!" name)source_target_full_formers_theorems;;
