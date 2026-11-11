(* Generated type validation establishes the stored declaration scope; rule
   checking preserves those exact constant records through installation. *)
open Con_leche;;
open Source_value_scope;;
open Source_rec_typecheck;;
open Source_rec_rulecheck;;
open Source_rec_stage;;
open Source_rec_store;;
let SOURCE_CLASS_REC_TYPE_SCOPED = prove
 (`!r env g k rc cvi c cvg. source_classRecTyOk r env g k rc cvi c=INR cvg ==>
   source_closedWithParams(cv_lparams cvg)(cv_type cvg)`,
  MESON_TAC[SOURCE_CLASS_REC_TY_GENERATED;SOURCE_CLASS_CONST_ACCEPTANCE;SOURCE_CHECK_CONSTANT_SCOPE]);;
let SOURCE_CLASS_REC_TYPES_SCOPED = prove
 (`!rcs r env g k cvs cs gens. source_classRecTysOk r env g k rcs cvs cs=INR gens ==>
   ALL(\cv. source_closedWithParams(cv_lparams cv)(cv_type cv))gens`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_REC_TYS_OK;injectivity "sum"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ALL];
    STRUCT_CASES_TAC(ISPEC `cvs:constant_val list`(cases "list")) THEN STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_CLASS_REC_TYS_OK;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
    REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[ALL] THEN
    ASM_MESON_TAC[SOURCE_CLASS_REC_TYPE_SCOPED]]);;
let SOURCE_CLASS_RECS_RULES_TYPES_SCOPED = prove
 (`!cvs cs r envT envR g recOf out. ALL(\cv. source_closedWithParams(cv_lparams cv)(cv_type cv))cvs /\
   source_classRecsRulesOk r envT envR g recOf cvs cs=INR out ==>
   ALL(\q. source_closedWithParams(cv_lparams(FST q))(cv_type(FST q)))out`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;injectivity "sum";ALL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ALL];
    STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;ALL;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
    REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL;FST] THEN ASM_MESON_TAC[]]);;
let SOURCE_GEN_REC_TYPES_SCOPED = prove
 (`!r env p nested params tbl rd ms cvs block out.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR out ==>
   ALL(\q. source_closedWithParams(cv_lparams(FST q))(cv_type(FST q)))out`,
  REWRITE_TAC[SOURCE_GEN_REC_CHECK;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS] THEN
  MESON_TAC[SOURCE_CLASS_REC_TYPES_SCOPED;SOURCE_CLASS_RECS_RULES_TYPES_SCOPED]);;
let SOURCE_CONS_BLOCK_RECS_SCOPED = prove
 (`!out find p i env. source_envScoped env /\
   ALL(\q. source_closedWithParams(cv_lparams(FST q))(cv_type(FST q)))out ==>
   source_envScoped(source_consBlockRecsT find p i out env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_SCOPE_CONS THEN ASM_REWRITE_TAC[SOURCE_CONSTANT_SCOPED;toConstantVal;const_value;distinctness "option"]);;
let SOURCE_GEN_REC_INSTALLED_SCOPED = prove
 (`!r env p nested params tbl rd ms cvs block out find i base.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR out /\ source_envScoped base ==>
   source_envScoped(source_consBlockRecsT find p i out base)`,
  MESON_TAC[SOURCE_GEN_REC_TYPES_SCOPED;SOURCE_CONS_BLOCK_RECS_SCOPED]);;
let source_rec_scope_theorems=[
 "SOURCE_CLASS_REC_TYPE_SCOPED",SOURCE_CLASS_REC_TYPE_SCOPED;
 "SOURCE_CLASS_REC_TYPES_SCOPED",SOURCE_CLASS_REC_TYPES_SCOPED;
 "SOURCE_CLASS_RECS_RULES_TYPES_SCOPED",SOURCE_CLASS_RECS_RULES_TYPES_SCOPED;
 "SOURCE_GEN_REC_TYPES_SCOPED",SOURCE_GEN_REC_TYPES_SCOPED;
 "SOURCE_CONS_BLOCK_RECS_SCOPED",SOURCE_CONS_BLOCK_RECS_SCOPED;
 "SOURCE_GEN_REC_INSTALLED_SCOPED",SOURCE_GEN_REC_INSTALLED_SCOPED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE REC SCOPE VERIFIED] %s\n%!" name)source_rec_scope_theorems;;
