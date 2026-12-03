(* Every accept of the two-phase source reference is reconstructed as an
   actual sequential source fold. This theorem concerns the same supplied
   operations in both phases; cached memo/fuel refinement is separate. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_full_dispatch;;
open Source_table_invariant;;
open Source_split_checks;;
open Source_split_install;;
open Source_split_view;;
open Source_split_trace;;
open Source_split_completion;;
open Source_split_run_prefix;;
let SOURCE_SPLIT_RECORDED_CHECK = prove
 (`!r final fe kind cv value i pend.
   source_splitView final(LENGTH(source_fullConsts fe))=fe /\
   ALL(\pc. source_splitCheckPending r final pc=INR T)(source_splitRecord kind cv value i fe pend) ==>
   source_splitCheckGroup r(source_flattenEnv fe)(SourceSplitGroup kind cv value)=INR T`,
  SIMP_TAC[SOURCE_SPLIT_RECORD;ALL_APPEND;ALL;SOURCE_SPLIT_CHECK_PENDING;
    SOURCE_SPLIT_PENDING_GROUP;SOURCE_SPLIT_PENDING_VIS]);;
let SOURCE_SPLIT_STEP_COMPLETE = prove
 (`!decl r pins i fe pend next pend' final.
   source_splitInstallStep r pins i fe pend decl=INR(next,pend') /\
   source_splitView final(LENGTH(source_fullConsts fe))=fe /\
   ALL(\pc. source_splitCheckPending r final pc=INR T)pend' ==>
   source_checkFullDecl r pins fe decl=INR next`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_SPLIT_INSTALL_STEP] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_SPLIT_INSTALL_GUARDS;SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  MESON_TAC[SOURCE_SPLIT_RECORDED_CHECK;SOURCE_SPLIT_HEADER_RUN;SOURCE_SPLIT_VALUE_RUN;
    SOURCE_SPLIT_DEFINITION_COMPLETE;SOURCE_SPLIT_OPAQUE_COMPLETE;SOURCE_SPLIT_THEOREM_COMPLETE]);;
let SOURCE_SPLIT_DECL_BODY = prove
 (`!r pins i fe pend decl j out pend'.
   source_splitInstallDecl r pins(i,fe,pend)decl=INR(j,out,pend') ==>
   source_splitInstallStep r pins i fe pend decl=INR(out,pend') /\ j=SUC i /\ source_andPinOk decl`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPLIT_INSTALL_DECL;FST;SND;LET_DEF;LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "sum"] THEN
  STRUCT_CASES_TAC(ISPEC `source_splitInstallStep r pins i fe pend decl`(cases "sum")) THEN
  ASM_REWRITE_TAC[distinctness "sum";injectivity "sum";PAIR_EQ] THEN MESON_TAC[PAIR]);;
let SOURCE_SPLIT_CHECKS_RETAIN = prove
 (`!r final earlier later. source_splitPendingExtends earlier later /\
   ALL(\pc. source_splitCheckPending r final pc=INR T)later ==>
   ALL(\pc. source_splitCheckPending r final pc=INR T)earlier`,
  REWRITE_TAC[SOURCE_SPLIT_PENDING_EXTENDS] THEN MESON_TAC[ALL_APPEND]);;
let SOURCE_SPLIT_RUN_REFINEMENT = prove
 (`!ds r pins i fe pend j final finalPend.
   source_fullTablesWF fe /\ source_splitInstallRun r pins ds(i,fe,pend)(j,final,finalPend) /\
   ALL(\pc. source_splitCheckPending r final pc=INR T)finalPend ==>
   source_checkFullFold r pins fe ds=INR final`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_SPLIT_INSTALL_RUN_FOLD;SOURCE_SPLIT_INSTALL_FOLD;SOURCE_CHECK_FULL_FOLD;
      injectivity "sum";PAIR_EQ] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_splitInstallRun r pins(CONS h t)(i,fe,pend)(j,final,finalPend)`) THEN
  REWRITE_TAC[SOURCE_SPLIT_INSTALL_RUN_FOLD;SOURCE_SPLIT_INSTALL_FOLD;SOURCE_SPLIT_TAGGED_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `mid:num#source_full_env#source_split_pending list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_splitInstallRun r pins t
    (FST mid,FST(SND mid),SND(SND mid))(j,final,finalPend)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_SPLIT_INSTALL_RUN_FOLD;PAIR];ALL_TAC] THEN
  SUBGOAL_THEN `source_fullTablesWF(FST(SND(mid:num#source_full_env#source_split_pending list)))`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_SPLIT_DECL_FRAME;PAIR];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\pc. source_splitCheckPending r final pc=INR T)
    (SND(SND(mid:num#source_full_env#source_split_pending list)))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPLIT_RUN_PENDING;SOURCE_SPLIT_CHECKS_RETAIN];ALL_TAC] THEN
  SUBGOAL_THEN `source_splitView final(LENGTH(source_fullConsts fe))=fe` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPLIT_ACTUAL_RUN_PREFIX];ALL_TAC] THEN
  SUBGOAL_THEN `source_checkFullDecl r pins fe h=
    INR(FST(SND(mid:num#source_full_env#source_split_pending list)))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPLIT_DECL_BODY;SOURCE_SPLIT_STEP_COMPLETE;PAIR];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`pins:nat_pin_set list`;
    `FST(mid:num#source_full_env#source_split_pending list)`;
    `FST(SND(mid:num#source_full_env#source_split_pending list))`;
    `SND(SND(mid:num#source_full_env#source_split_pending list))`;
    `j:num`;`final:source_full_env`;`finalPend:source_split_pending list`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_INR]);;
let SOURCE_SPLIT_FOLD_REFINEMENT = prove
 (`!r pins ds out. source_splitCheckDecls r pins ds=INR out ==>
   source_checkFullFold r pins source_fullEmpty ds=INR out`,
  REWRITE_TAC[SOURCE_SPLIT_CHECKED_TRACE] THEN
  MESON_TAC[SOURCE_SPLIT_RUN_REFINEMENT;SOURCE_FULL_EMPTY_TABLES_WF]);;
let source_split_refinement_theorems=[
 "SOURCE_SPLIT_RECORDED_CHECK",SOURCE_SPLIT_RECORDED_CHECK;
 "SOURCE_SPLIT_STEP_COMPLETE",SOURCE_SPLIT_STEP_COMPLETE;
 "SOURCE_SPLIT_DECL_BODY",SOURCE_SPLIT_DECL_BODY;
 "SOURCE_SPLIT_CHECKS_RETAIN",SOURCE_SPLIT_CHECKS_RETAIN;
 "SOURCE_SPLIT_RUN_REFINEMENT",SOURCE_SPLIT_RUN_REFINEMENT;
 "SOURCE_SPLIT_FOLD_REFINEMENT",SOURCE_SPLIT_FOLD_REFINEMENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SPLIT REFINEMENT VERIFIED] %s\n%!" name)source_split_refinement_theorems;;
