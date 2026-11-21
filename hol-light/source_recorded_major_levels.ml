(* The own-class valuation uses the exact declared universe projection.
   Stored former syntax makes its source sort invariant under projection;
   arbitrary undeclared coordinates and index packing remain untouched. *)
open Con_leche;;
open Source_pass_recovery_entry;;
open Source_major_arity_run;;
open Source_ctor_universe_values;;
open Source_recorded_lfp_data;;
let SOURCE_FORMER_ENTRY_LEVEL_IDENTITY = prove
 (`!D env m n cv caps phi.
   source_lfpFormerEntry D env m n cv caps /\ cv_lparams cv=source_lfpLparams D ==>
   source_lfpLevel D(Level_substFn phi(source_lfpLparams D)(MAP LParam(source_lfpLparams D)))=
    source_lfpLevel D phi`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_levelParams(source_lfpLparams D)(source_formerSort cv)` ASSUME_TAC THENL
   [UNDISCH_TAC `source_closedWithParams(cv_lparams cv)(cv_type cv)` THEN
    ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis(source_lfpOwnParams D m)
      (source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv)))=cv_type cv`)] THEN
    ASM_REWRITE_TAC[SOURCE_CLOSED_WITH_PARAMS;SOURCE_MK_PIS_PARAMS;SOURCE_EXPR_PARAMS] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `Level_eval(Level_substFn phi(source_lfpLparams D)(MAP LParam(source_lfpLparams D)))
    (source_formerSort cv)=Level_eval phi(source_formerSort cv)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LEVEL_EVAL_SUBST] THEN ASM_SIMP_TAC[SOURCE_LEVEL_IDENTITY];ALL_TAC] THEN
  ASM_MESON_TAC[]);;
let SOURCE_RECORDED_OWN_MAJOR_LEVELS = prove
 (`!S cval prior ctx iws p1 outs D cvs hs out major i m cv caps phi.
   D=source_recordedLfpData S cval prior ctx iws p1 outs /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_majorArityRun out p1 major /\ source_majorMember major=SOME i /\
   source_lfpFormerEntry D out m(source_majorInd major)cv caps /\ cv_lparams cv=source_lfpLparams D ==>
   source_majorLevels major=MAP LParam(source_lfpLparams D) /\
   source_lfpLevel D(Level_substFn phi(source_lfpLparams D)(source_majorLevels major))=
    Level_eval phi(source_bs_resSort p1) /\
   Level_substFn(Level_substFn phi(source_lfpLparams D)(source_majorLevels major))
    (source_lfpLparams D)(MAP LParam(source_lfpLparams D))=
    Level_substFn phi(source_lfpLparams D)(source_majorLevels major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxLps ctx=source_blockLps p1 /\ source_ctxSort ctx=source_bs_resSort p1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs)` THEN
    REWRITE_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_CTXLPS;SOURCE_CTXSORT];ALL_TAC] THEN
  SUBGOAL_THEN `source_majorLevels major=MAP LParam(source_lfpLparams D)` ASSUME_TAC THENL
   [UNDISCH_TAC `source_majorArityRun out p1 major` THEN
    ASM_REWRITE_TAC[SOURCE_MAJOR_ARITY_RUN;SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_LPARAMS] THEN MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ASSUME `source_majorLevels major=MAP LParam(source_lfpLparams D)`;SOURCE_DECLARED_SUBST_RESTRICT] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`out:kenv`;`m:num`;`source_majorInd major`;`cv:constant_val`;
    `caps:ind_caps`;`phi:kname->num`]SOURCE_FORMER_ENTRY_LEVEL_IDENTITY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_LEVEL;SOURCE_LFP_SORT]);;
let source_recorded_major_levels_theorems=[
 "SOURCE_FORMER_ENTRY_LEVEL_IDENTITY",SOURCE_FORMER_ENTRY_LEVEL_IDENTITY;
 "SOURCE_RECORDED_OWN_MAJOR_LEVELS",SOURCE_RECORDED_OWN_MAJOR_LEVELS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED MAJOR LEVELS VERIFIED] %s\n%!" name)source_recorded_major_levels_theorems;;
