(* Selected constructor fields reduce to the actual source argument index. *)
open Con_leche;;
open Spine_model;;
open Source_syntax;;
open Source_claims;;
open Source_inference;;
open Source_list_inst;;
open Source_bulk_syntax;;
open Source_nat_reduction;;
open Source_identity_unwrap;;
open Source_projection;;
open Source_projection_types;;
open Source_projection_fields;;
let SOURCE_PROJECTION_SELECTED = prove
 (`!S cval env phi d sn i e entry us. source_projectionFields S cval env /\
   Env_findProj env sn i=SOME entry /\ getAppFn e=EConst(source_pe_ctor entry)us /\
   LENGTH us=LENGTH(source_pe_levelparams entry) /\
   LENGTH(getAppArgs e)=source_pe_numparams entry+source_pe_numfields entry /\
   i<source_pe_numfields entry /\ source_entryFireOk entry us ==>
   source_redClaim S cval env phi d(EProj sn i e)(source_nth(source_pe_numparams entry+i)(getAppArgs e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_pe_numparams entry+i<LENGTH(getAppArgs e)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FIELD_INDEX_BOUND];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(source_nth(source_pe_numparams entry+i)(getAppArgs e))(getAppArgs e)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NTH_MEM THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_RED_CLAIM;SOURCE_FRAME_PROJ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ALL(source_frame d)(getAppArgs e)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_LEAVES_SUB;SOURCE_FVARLEAVES] THEN ASM_MESON_TAC[SOURCE_SPINE_ARG_SUB;SOURCE_LEAVES_SUB;MKAPPN_GETAPP];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedDenoted S cval env(source_readAt d e)phi rho` ASSUME_TAC THENL
   [UNDISCH_TAC `GradedDenoted S cval env(source_readAt d(EProj sn i e))phi rho` THEN
    REWRITE_TAC[SOURCE_READ_PROJ;GradedDenoted] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d e=mkAppN(EConst(source_pe_ctor entry)us)(MAP(source_readAt d)(getAppArgs e))` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN ASM_REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN];ALL_TAC] THEN
  MP_TAC(ISPECL[`MAP(source_readAt d)(getAppArgs e)`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`rho:num->V`;`EConst(source_pe_ctor entry)us`]GRADED_SPINE_INV) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ALL_MAP;GSYM MAP_o;o_DEF;SOURCE_PROJECTION_HEAD_RHO] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  SUBGOAL_THEN `st_field S(SUC i)(spine_apps S(source_projectionHead S cval env phi(source_pe_ctor entry)us)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)(getAppArgs e)))=
    EL(source_pe_numparams entry+i)(MAP(\a. interp S cval env(source_readAt d a)phi rho)(getAppArgs e))` ASSUME_TAC THENL
   [UNDISCH_TAC `source_projectionFields S cval env` THEN REWRITE_TAC[SOURCE_PROJECTION_FIELDS] THEN
    DISCH_THEN(MP_TAC o SPECL[`sn:kname`;`i:num`;`entry:proj_entry`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL[`phi:kname->num`;`us:klevel list`;
      `MAP(\a. interp S cval env(source_readAt d a)phi rho)(getAppArgs e)`]) THEN
    ASM_REWRITE_TAC[LENGTH_MAP] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `~(interp S cval env(source_readAt d(EProj sn i e))phi rho=st_pt S)` THEN
    ASM_REWRITE_TAC[SOURCE_READ_PROJ;interp;SPINE_INTERP_APPS;GSYM MAP_o;o_DEF;SOURCE_PROJECTION_HEAD_RHO];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_READ_PROJ;interp;SPINE_INTERP_APPS;GSYM MAP_o;o_DEF;SOURCE_PROJECTION_HEAD_RHO] THEN
  ASM_SIMP_TAC[SOURCE_NTH_MAP_VALUE]);;
let source_projection_selected_theorems = ["SOURCE_PROJECTION_SELECTED",SOURCE_PROJECTION_SELECTED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROJECTION SELECTED VERIFIED] %s\n%!" name)source_projection_selected_theorems;;
