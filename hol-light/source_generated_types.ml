(* Generated recursor signatures retain their actual acceptance checks;
   semantic type grading follows from the constructor environment's core. *)
open Con_leche;;
let SOURCE_CLASS_REC_TYPES_CHECKED = prove
 (`!rcs r env g k cvs cs gens. source_classRecTysOk r env g k rcs cvs cs=INR gens ==>
   ALL(\cv. source_classConstOk r env cv=INR T)gens`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_REC_TYS_OK;injectivity "sum"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ALL];
    STRUCT_CASES_TAC(ISPEC `cvs:constant_val list`(cases "list")) THEN STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_CLASS_REC_TYS_OK;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
    REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[ALL] THEN
    ASM_MESON_TAC[SOURCE_CLASS_REC_TY_GENERATED]]);;
let SOURCE_CLASS_RECS_RULES_PROPERTIES = prove
 (`!cvs cs r envT envR g recOf out P:constant_val->bool. ALL P cvs /\
   source_classRecsRulesOk r envT envR g recOf cvs cs=INR out ==> ALL(\q. P(FST q))out`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;injectivity "sum";ALL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ALL];
    STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;ALL;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
    REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL;FST] THEN ASM_MESON_TAC[]]);;
let SOURCE_GEN_REC_TYPES_CHECKED = prove
 (`!r env p nested params tbl rd ms cvs block out.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR out ==>
   ALL(\q. source_classConstOk r env(FST q)=INR T)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GEN_REC_CHECK;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS] THEN REPEAT STRIP_TAC THEN
  (fun ((asl,w)as goal)->
   let args th=let lhs,rhs=dest_eq(concl th) in let f,xs=strip_comb lhs in
    if fst(dest_const f)="source_classRecsRulesOk" then xs,rand rhs else failwith "rule run" in
   let xs,out=args(List.find(fun th->can args th)(List.map snd asl)) in
   MATCH_MP_TAC(BETA_RULE(SPECL[List.nth xs 5;List.nth xs 6;List.nth xs 0;List.nth xs 1;List.nth xs 2;
    List.nth xs 3;List.nth xs 4;out;`\cv. source_classConstOk r env cv=INR T`]SOURCE_CLASS_RECS_RULES_PROPERTIES))goal) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CLASS_REC_TYPES_CHECKED]);;
let SOURCE_GEN_REC_TYPES_GRADED = prove
 (`!S cval env phi rho r p nested params tbl rd ms cvs block out.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR out ==>
   ALL(\q. source_gradedTy S cval env phi rho(cv_type(FST q)))out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP SOURCE_GEN_REC_TYPES_CHECKED
    (ASSUME `source_genRecCheck r env p nested params tbl rd ms cvs block=INR out`)) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[SOURCE_CLASS_CONST_TYPE]);;
let source_generated_types_theorems=[
 "SOURCE_CLASS_REC_TYPES_CHECKED",SOURCE_CLASS_REC_TYPES_CHECKED;
 "SOURCE_CLASS_RECS_RULES_PROPERTIES",SOURCE_CLASS_RECS_RULES_PROPERTIES;
 "SOURCE_GEN_REC_TYPES_CHECKED",SOURCE_GEN_REC_TYPES_CHECKED;
 "SOURCE_GEN_REC_TYPES_GRADED",SOURCE_GEN_REC_TYPES_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE GENERATED TYPES VERIFIED] %s\n%!" name)source_generated_types_theorems;;
