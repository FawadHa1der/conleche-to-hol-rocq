(* A graded generated lambda telescope accepts its actual fitted input.
   The application slots are constructed from the checked lambda domains. *)
open Con_leche;;
open Source_reading_lambdas;;
let SOURCE_MK_LAMS_FITTED_SLOTS = prove
 (`!fs S cval env phi rho body values.
   SetTheory S /\ GradedDenoted S cval env(source_mkLams fs body)phi rho /\
   source_spineFit S cval env phi rho fs values ==>
   spine_slots S(interp S cval env(source_mkLams fs body)phi rho)values`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_SPINE_FIT;SOURCE_MK_LAMS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[spine_slots];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ih") THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `values:V list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;SOURCE_MK_LAMS;GradedDenoted] THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S(interp S cval env(ELam h(source_mkLams t body))phi rho)
    (st_piV S(interp S cval env h phi rho)B)` ASSUME_TAC THENL
   [REWRITE_TAC[interp] THEN MATCH_MP_TAC ST_LAMV_MEM THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SPINE_SLOTS_CONS_PIV THEN
  MAP_EVERY EXISTS_TAC[`interp S cval env h phi rho`;`B:V->V`] THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[interp;ST_APP_LAMV_ALL] THEN
  USE_THEN "ih"(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `vpush(a0:V)rho`;`body:kexpr`;`a1:V list`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];DISCH_THEN MATCH_ACCEPT_TAC]);;
let SOURCE_GENERATED_LAMS_FITTED_SLOTS = prove
 (`!fs d body S cval env phi rho values.
   SetTheory S /\ source_rawFieldFrames d(MAP source_eraseFVarTys fs) /\
   source_fvarRange body<=d+LENGTH fs /\ source_bvarBound body=0 /\
   GradedDenoted S cval env(source_readAt d(source_closeLams fs d body))phi rho /\
   source_spineFit S cval env phi rho(source_readFields d fs)values ==>
   spine_slots S(interp S cval env(source_readAt d(source_closeLams fs d body))phi rho)values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readAt d(source_closeLams fs d body)=
    source_mkLams(source_readFields d fs)(source_readAt(d+LENGTH fs)body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_READ_CLOSE_LAMS_BOUNDS THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_MK_LAMS_FITTED_SLOTS THEN ASM_MESON_TAC[]);;
let source_generated_fitted_slots_theorems=["SOURCE_MK_LAMS_FITTED_SLOTS",SOURCE_MK_LAMS_FITTED_SLOTS;
 "SOURCE_GENERATED_LAMS_FITTED_SLOTS",SOURCE_GENERATED_LAMS_FITTED_SLOTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED FITTED SLOTS VERIFIED] %s\n%!" name)source_generated_fitted_slots_theorems;;
