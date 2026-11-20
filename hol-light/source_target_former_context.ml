(* The temporary full-former variables used by targetClassMatch inhabit
   their actual declaration types in the extended parameter context. *)
open Con_leche;;
open Source_target_full_formers;;
open Source_level_support;;
open Source_hole_satisfaction;;
let SOURCE_TARGET_NAMED_FORMER_TYPED = prove
 (`!S cval env phi rho n cv caps ks d.
   GradedEnvModel S env cval /\ Env_find env n=SOME(CIIndAll cv caps) /\
   cv_lparams cv=ks /\ source_closedWithParams ks(cv_type cv) ==>
   source_frame d(cv_type cv) /\ source_gradedTy S cval env phi rho(source_readAt d(cv_type cv)) /\
   st_mem S(interp S cval env(EConst n(MAP LParam ks))phi(\i. st_empty S))
    (interp S cval env(source_readAt d(cv_type cv))phi rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLOSED_WITH_PARAMS] THEN STRIP_TAC THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_READ_AT;SOURCE_CLOSE_NO_FVARS] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`n:kname`;`CIIndAll cv caps`;
    `phi:kname->num`;`rho:num->V`;`MAP LParam ks`]GEM_TYPE) THEN
  ASM_SIMP_TAC[toConstantVal;LENGTH_MAP;SOURCE_EXPR_IDENTITY] THEN
  REWRITE_TAC[SOURCE_GRADEDTY;interp] THEN MESON_TAC[]);;
let SOURCE_TARGET_FORMER_ROWS_TYPED = prove
 (`!cvs S cval env phi rho ks d.
   GradedEnvModel S env cval /\
   ALL(\cv. cv_lparams cv=ks /\ source_closedWithParams ks(cv_type cv) /\
     ?caps. Env_find env(cv_name cv)=SOME(CIIndAll cv caps))cvs ==>
   ALL2(\ty x. source_frame d ty /\ source_gradedTy S cval env phi rho(source_readAt d ty) /\
    st_mem S x(interp S cval env(source_readAt d ty)phi rho))
    (MAP cv_type cvs)(source_targetFormerValues S cval env phi(MAP LParam ks)(MAP cv_name cvs))`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MAP;SOURCE_TARGET_FORMER_VALUES;ALL2];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;MAP;SOURCE_TARGET_FORMER_VALUES;ALL2] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_TARGET_NAMED_FORMER_TYPED THEN EXISTS_TAC `caps:ind_caps` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `rho:num->V`;`ks:kname list`;`d:num`]) THEN ASM_REWRITE_TAC[SOURCE_TARGET_FORMER_VALUES]]);;
let SOURCE_TARGET_HOLE_TYPES = prove
 (`!tys np. MAP source_fvarTypeD(source_targetHoles tys np)=tys`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TARGET_HOLES;LIST_EQ;LENGTH_MAP;LENGTH_LIST_OF_SEQ] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EL_MAP;LENGTH_MAP;LENGTH_LIST_OF_SEQ;EL_LIST_OF_SEQ;I_THM;SOURCE_FVAR_TYPE;SOURCE_GET_DEFAULT]);;
let SOURCE_TARGET_FORMER_CONTEXT = prove
 (`!vars cvs S cval env phi rho ks.
   GradedEnvModel S env cval /\ GSat S cval env(source_variableContext vars)phi rho /\
   ALL(\cv. cv_lparams cv=ks /\ source_closedWithParams ks(cv_type cv) /\
     ?caps. Env_find env(cv_name cv)=SOME(CIIndAll cv caps))cvs ==>
   GSat S cval env(source_variableContext(APPEND vars(source_targetHoles(MAP cv_type cvs)(LENGTH vars))))phi
    (source_consValues(source_targetFormerValues S cval env phi(MAP LParam ks)(MAP cv_name cvs))rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_HOLE_CONTEXT_GSAT THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_HOLE_TYPES] THEN MATCH_MP_TAC SOURCE_TARGET_FORMER_ROWS_TYPED THEN
  ASM_REWRITE_TAC[]);;
let source_target_former_context_theorems=[
 "SOURCE_TARGET_NAMED_FORMER_TYPED",SOURCE_TARGET_NAMED_FORMER_TYPED;
 "SOURCE_TARGET_FORMER_ROWS_TYPED",SOURCE_TARGET_FORMER_ROWS_TYPED;
 "SOURCE_TARGET_HOLE_TYPES",SOURCE_TARGET_HOLE_TYPES;
 "SOURCE_TARGET_FORMER_CONTEXT",SOURCE_TARGET_FORMER_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TARGET FORMER CONTEXT VERIFIED] %s\n%!" name)source_target_former_context_theorems;;
