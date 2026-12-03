(* Changing recursor rules does not change the declaration data observed
   by semantic reading or grading. The actual store bridge derives this view. *)
open Con_leche;;
open Recursor_transfer;;
let SOURCE_READING_VIEW = new_definition
 `source_readingView env env' <=> env_tables env'=env_tables env /\
   !c us. (?ci. Env_find env c=SOME ci /\ cv_lparams(toConstantVal ci)=us) <=>
          (?ci. Env_find env' c=SOME ci /\ cv_lparams(toConstantVal ci)=us)`;;
let SOURCE_READING_VIEW_CONSTANT = prove
 (`!S cval env env' c us phi rho. source_readingView env env' ==>
   interp S cval env'(EConst c us)phi rho=interp S cval env(EConst c us)phi rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_READING_VIEW] THEN STRIP_TAC THEN
  ASM_CASES_TAC `?ci. Env_find env c=SOME ci` THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `ci:constant_info`) THEN
    SUBGOAL_THEN `?ci'. Env_find env' c=SOME ci' /\ cv_lparams(toConstantVal ci')=cv_lparams(toConstantVal ci)`
      (X_CHOOSE_THEN `ci':constant_info` STRIP_ASSUME_TAC) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
      `c:kname`;`us:klevel list`;`ci:constant_info`]INTERP_ECONST_SOME) THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env':kenv`;`phi:kname->num`;`rho:num->V`;
      `c:kname`;`us:klevel list`;`ci':constant_info`]INTERP_ECONST_SOME) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    SUBGOAL_THEN `~(?ci. Env_find env' c=SOME ci)` ASSUME_TAC THENL [ASM_MESON_TAC[];ASM_REWRITE_TAC[interp]]]);;
let SOURCE_READING_VIEW_INTERP = prove
 (`!e S cval env env' phi rho. source_readingView env env' ==>
   interp S cval env' e phi rho=interp S cval env e phi rho`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[interp];REWRITE_TAC[interp];REWRITE_TAC[interp];
    MATCH_ACCEPT_TAC SOURCE_READING_VIEW_CONSTANT;
    STRIP_TAC THEN ASM_SIMP_TAC[interp];STRIP_TAC THEN ASM_SIMP_TAC[interp];
    STRIP_TAC THEN ASM_SIMP_TAC[interp];STRIP_TAC THEN ASM_SIMP_TAC[interp];
    REWRITE_TAC[interp];STRIP_TAC THEN ASM_SIMP_TAC[interp]]);;
let SOURCE_READING_VIEW_LEVELS = prove
 (`!env env'. source_readingView env env' ==> !c P.
   ((?ci. Env_find env' c=SOME ci /\ P(cv_lparams(toConstantVal ci))) <=>
    (?ci. Env_find env c=SOME ci /\ P(cv_lparams(toConstantVal ci))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_READING_VIEW] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_READING_VIEW_LITERAL = prove
 (`!env env' l. source_readingView env env' ==> (WellDenoted_lit env' l <=> WellDenoted_lit env l)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP(SPECL[`env:kenv`;`env':kenv`]SOURCE_READING_VIEW_LEVELS)
    (ASSUME `source_readingView env env'`)) THEN DISCH_THEN(LABEL_TAC "levels") THEN
  SPEC_TAC(`l:kliteral`,`l:kliteral`) THEN MATCH_MP_TAC literal_INDUCT THEN
  REWRITE_TAC[WellDenoted_lit;natLit_wf;strLit_wf;LEFT_EXISTS_AND_THM;RIGHT_EXISTS_AND_THM] THEN
  USE_THEN "levels"(fun th->REWRITE_TAC[th]));;
let SOURCE_READING_VIEW_GRADED = prove
 (`!e S cval env env' phi rho. source_readingView env env' ==>
   (GradedDenoted S cval env' e phi rho <=> GradedDenoted S cval env e phi rho)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[GradedDenoted];REWRITE_TAC[GradedDenoted];REWRITE_TAC[GradedDenoted];
    REWRITE_TAC[SOURCE_READING_VIEW;GradedDenoted] THEN MESON_TAC[];
    STRIP_TAC THEN ASM_SIMP_TAC[GradedDenoted;SOURCE_READING_VIEW_INTERP];
    STRIP_TAC THEN ASM_SIMP_TAC[GradedDenoted;SOURCE_READING_VIEW_INTERP];
    STRIP_TAC THEN ASM_SIMP_TAC[GradedDenoted;SOURCE_READING_VIEW_INTERP];
    STRIP_TAC THEN ASM_SIMP_TAC[GradedDenoted;SOURCE_READING_VIEW_INTERP];
    REWRITE_TAC[GradedDenoted] THEN MESON_TAC[SOURCE_READING_VIEW_LITERAL];
    STRIP_TAC THEN ASM_SIMP_TAC[GradedDenoted;ENV_FINDPROJ] THEN ASM_MESON_TAC[SOURCE_READING_VIEW]]);;
let source_reading_view_theorems=[
 "SOURCE_READING_VIEW_CONSTANT",SOURCE_READING_VIEW_CONSTANT;
 "SOURCE_READING_VIEW_INTERP",SOURCE_READING_VIEW_INTERP;
 "SOURCE_READING_VIEW_LEVELS",SOURCE_READING_VIEW_LEVELS;
 "SOURCE_READING_VIEW_LITERAL",SOURCE_READING_VIEW_LITERAL;
 "SOURCE_READING_VIEW_GRADED",SOURCE_READING_VIEW_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE READING VIEW VERIFIED] %s\n%!" name)source_reading_view_theorems;;
