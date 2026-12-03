(* The generated type check really runs checkConstantVal in env, before
   the rule overlay is installed. Its duplicate-name guard supplies the
   freshness of the final recursor rows in that same environment. *)
open Con_leche;;
open Source_resolution_constructor_store;;
open Source_resolution_rec_checks;;
open Source_rec_names_accepted;;
open Source_former_fold;;
open Source_declaration_checks;;
open Source_lambda;;
open Source_inference;;
open Source_rec_typecheck;;
open Source_rec_rulecheck;;
open Source_rec_stage;;
let SOURCE_CLASS_REC_TYPE_FRESH = prove
 (`!r env g k rc cvi c cvg. source_classRecTyOk r env g k rc cvi c=INR cvg ==>
   Env_find env(cv_name cvg)=NONE`,
  MESON_TAC[SOURCE_CLASS_REC_TY_GENERATED;SOURCE_CLASS_CONST_ACCEPTANCE;SOURCE_CHECK_CONSTANT_RUN]);;
let SOURCE_CLASS_REC_TYPES_FRESH = prove
 (`!rcs r env g k cvs cs gens. source_classRecTysOk r env g k rcs cvs cs=INR gens ==>
   ALL(\cv. Env_find env(cv_name cv)=NONE)gens`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_REC_TYS_OK;injectivity "sum"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ALL];
    STRUCT_CASES_TAC(ISPEC `cvs:constant_val list`(cases "list")) THEN STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_CLASS_REC_TYS_OK;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
    REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[ALL] THEN
    ASM_MESON_TAC[SOURCE_CLASS_REC_TYPE_FRESH]]);;
let SOURCE_CLASS_RECS_RULES_TYPES_FRESH = prove
 (`!cvs cs r envT envR g recOf out env. ALL(\cv. Env_find env(cv_name cv)=NONE)cvs /\
   source_classRecsRulesOk r envT envR g recOf cvs cs=INR out ==>
   ALL(\q. Env_find env(cv_name(FST q))=NONE)out`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;injectivity "sum";ALL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ALL];
    STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;ALL;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
    REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL;FST] THEN ASM_MESON_TAC[]]);;
let SOURCE_GEN_REC_TYPES_FRESH = prove
 (`!r env p nested params tbl rd ms cvs block out.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR out ==>
   ALL(\q. Env_find env(cv_name(FST q))=NONE)out`,
  REWRITE_TAC[SOURCE_GEN_REC_CHECK;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS] THEN
  MESON_TAC[SOURCE_CLASS_REC_TYPES_FRESH;SOURCE_CLASS_RECS_RULES_TYPES_FRESH]);;
let SOURCE_GEN_REC_ROWS_FRESH = prove
 (`!r env p nested params tbl rd ms cvs block out.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR out ==>
   source_formersFresh env(MAP FST out)`,
  REWRITE_TAC[SOURCE_FORMERS_FRESH;ALL_MAP;GSYM MAP_o;o_DEF] THEN
  MESON_TAC[SOURCE_GEN_REC_TYPES_FRESH;SOURCE_GEN_REC_NAMES_NODUP]);;
let source_generated_rec_fresh_theorems=[
 "SOURCE_CLASS_REC_TYPE_FRESH",SOURCE_CLASS_REC_TYPE_FRESH;
 "SOURCE_CLASS_REC_TYPES_FRESH",SOURCE_CLASS_REC_TYPES_FRESH;
 "SOURCE_CLASS_RECS_RULES_TYPES_FRESH",SOURCE_CLASS_RECS_RULES_TYPES_FRESH;
 "SOURCE_GEN_REC_TYPES_FRESH",SOURCE_GEN_REC_TYPES_FRESH;
 "SOURCE_GEN_REC_ROWS_FRESH",SOURCE_GEN_REC_ROWS_FRESH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED REC FRESH VERIFIED] %s\n%!" name)source_generated_rec_fresh_theorems;;
