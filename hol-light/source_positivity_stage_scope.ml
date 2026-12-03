(* Former installation covers prior declarations while marking the new
   root block by its exact mutual-name list. This is the lookup scope at
   positivity time; current constructor declarations are not needed. *)
open Con_leche;;
open Source_former_lookup;;
open Source_block_metadata;;
open Source_stored_lfp_state;;
let SOURCE_POS_FORMER_SCOPE = new_definition
 `source_posFormerScope env blocks roots <=> !n cv caps.
   Env_find env n=SOME(CIIndAll cv caps) ==>
   (MEM n roots /\ caps_all caps=roots) \/
   (?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n)`;;
let SOURCE_FORMERS_LOOKUP_CAPS_ALL = prove
 (`!cvs p isRec i env n cv caps.
   MEM n(MAP cv_name cvs) /\ Env_find(source_consBlockInds p isRec cvs i env)n=SOME(CIIndAll cv caps) ==>
   caps_all caps=source_memberNames p`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MAP;MEM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `MEM(n:kname)(MAP cv_name t)` THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC
     [`isRec:bool`;`SUC i`;`MK_env(CONS(CIIndAll h(source_blockCapsAt p i isRec))(env_consts env))(env_tables env)`;
      `n:kname`;`cv:constant_val`] THEN ASM_MESON_TAC[SOURCE_CONS_BLOCK_INDS];ALL_TAC] THEN
  SUBGOAL_THEN `n=cv_name h` ASSUME_TAC THENL [ASM_MESON_TAC[MAP;MEM];ALL_TAC] THEN
  UNDISCH_TAC `Env_find(source_consBlockInds p isRec(CONS h t)i env)n=SOME(CIIndAll cv caps)` THEN
  REWRITE_TAC[SOURCE_CONS_BLOCK_INDS] THEN ASM_SIMP_TAC[SOURCE_FORMERS_LOOKUP_OTHER] THEN
  ASM_REWRITE_TAC[ENV_FIND;env_consts;find_const;ci_name;toConstantVal] THEN
  REWRITE_TAC[injectivity "option";injectivity "constant_info"] THEN STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_BLOCK_CAPS_COMMON]);;
let SOURCE_BLOCK_FORMERS_SCOPE = prove
 (`!r prior p isRec env cvs p1 blocks.
   source_lfpFormerCover prior blocks /\ source_checkBlockInds r prior p isRec=INR(env,cvs,p1) ==>
   source_posFormerScope env blocks(source_memberNames p1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `env=source_consBlockInds p1 isRec cvs 0 prior /\ MAP cv_name cvs=source_memberNames p1`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN;SOURCE_BLOCK_INDS_NAMES];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_POS_FORMER_SCOPE] THEN MAP_EVERY X_GEN_TAC[`n:kname`;`cv:constant_val`;`caps:ind_caps`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `MEM(n:kname)(source_memberNames p1)` THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FORMERS_LOOKUP_CAPS_ALL THEN
    MAP_EVERY EXISTS_TAC[`cvs:constant_val list`;`isRec:bool`;`0`;`prior:kenv`;`n:kname`;`cv:constant_val`] THEN ASM_MESON_TAC[];
    DISJ2_TAC THEN SUBGOAL_THEN `Env_find prior n=SOME(CIIndAll cv caps)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_FORMERS_LOOKUP_OTHER];ASM_MESON_TAC[SOURCE_LFP_FORMER_COVER]]]);;
let source_positivity_stage_scope_theorems=[
 "SOURCE_FORMERS_LOOKUP_CAPS_ALL",SOURCE_FORMERS_LOOKUP_CAPS_ALL;
 "SOURCE_BLOCK_FORMERS_SCOPE",SOURCE_BLOCK_FORMERS_SCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY STAGE SCOPE VERIFIED] %s\n%!" name)source_positivity_stage_scope_theorems;;
