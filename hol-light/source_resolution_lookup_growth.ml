(* Successful source checks keep every previous constant record unchanged.
   Batch stores may contain duplicates; freshness is relative to the input. *)
open Con_leche;;
open Source_resolution_table_fold;;
let SOURCE_LOOKUP_GROWTH_SAME_CONSTS = prove
 (`!env out. env_consts env=env_consts out ==> source_lookupGrowth env out`,
  REWRITE_TAC[SOURCE_LOOKUP_GROWTH;ENV_FIND] THEN MESON_TAC[]);;
let SOURCE_LOOKUP_GROWTH_BASE_CONS = prove
 (`!base env ci. source_lookupGrowth base env /\ Env_find base(ci_name ci)=NONE ==>
   source_lookupGrowth base(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REWRITE_TAC[SOURCE_LOOKUP_GROWTH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ENV_FIND;env_consts;find_const] THEN COND_CASES_TAC THEN
  ASM_MESON_TAC[ENV_FIND;distinctness "option"]);;
let SOURCE_SUM_CTORS_LOOKUP_GROWTH = prove
 (`!cs base env np. source_lookupGrowth base env /\ ALL(\c. Env_find base(cv_name(FST c))=NONE)cs ==>
   source_lookupGrowth base(source_consSumCtors np cs env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_SUM_CTORS;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_BASE_CONS THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal]);;
let SOURCE_BLOCK_CTORS_LOOKUP_GROWTH = prove
 (`!css base env np. source_lookupGrowth base env /\ ALL(ALL(\c. Env_find base(cv_name(FST c))=NONE))css ==>
   source_lookupGrowth base(source_consBlockCtors np css env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_CTORS;ALL] THEN ASM_MESON_TAC[SOURCE_SUM_CTORS_LOOKUP_GROWTH]);;
let SOURCE_CHECKED_CTORS_FRESH = prove
 (`!members r env0 env p q. source_checkBlockCtors r env0 env p members=INR q ==>
   ALL(ALL(\c. Env_find env(cv_name(FST c))=NONE))(FST q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`members:(source_member_shape#constant_val)list`;`r:source_calls`;`env0:kenv`;`env:kenv`;`p:source_block_shape`;
    `q:((constant_val#num)list)list#((klevel list)list)list`]SOURCE_BLOCK_CTORS_VALIDATED) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[SOURCE_CHECK_CONSTANT_RUN]);;
let SOURCE_ACCEPTED_CTORS_LOOKUP_GROWTH = prove
 (`!r env0 env p members q np. source_checkBlockCtors r env0 env p members=INR q ==>
   source_lookupGrowth env(source_consBlockCtors np(FST q)env)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_BLOCK_CTORS_LOOKUP_GROWTH THEN
  CONJ_TAC THENL [REWRITE_TAC[SOURCE_LOOKUP_GROWTH];ASM_MESON_TAC[SOURCE_CHECKED_CTORS_FRESH]]);;
let SOURCE_ACCEPTED_FORMERS_LOOKUP_GROWTH = prove
 (`!r env p isRec out cvs p1. source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==> source_lookupGrowth env out`,
  REWRITE_TAC[SOURCE_LOOKUP_GROWTH] THEN MESON_TAC[SOURCE_ACCEPTED_FORMERS_RESOLVED_LOOKUP;SOURCE_RESOLVED;distinctness "option"]);;
let SOURCE_RECS_LOOKUP_GROWTH = prove
 (`!rows base env find p i. source_lookupGrowth base env /\ ALL(\q. Env_find base(cv_name(FST q))=NONE)rows ==>
   source_lookupGrowth base(source_consBlockRecsT find p i rows env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_BASE_CONS THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal]);;
let SOURCE_CLASS_RECS_RULES_ALL = prove
 (`!cvs cs r envT envR g recOf out P. ALL P cvs /\ source_classRecsRulesOk r envT envR g recOf cvs cs=INR out ==>
   ALL(\q. P(FST q))out`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;injectivity "sum";ALL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ALL];
    STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;ALL;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
    REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL;FST] THEN ASM_MESON_TAC[]]);;
let SOURCE_CLASS_REC_TYPES_FRESH = prove
 (`!rcs r env g k cvs cs gens. source_classRecTysOk r env g k rcs cvs cs=INR gens ==>
   ALL(\cv. Env_find env(cv_name cv)=NONE)gens`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_REC_TYS_OK;injectivity "sum"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ALL];
    STRUCT_CASES_TAC(ISPEC `cvs:constant_val list`(cases "list")) THEN STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_CLASS_REC_TYS_OK;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
    REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[ALL] THEN
    ASM_MESON_TAC[SOURCE_CLASS_REC_TY_GENERATED;SOURCE_CLASS_CONST_ACCEPTANCE;SOURCE_CHECK_CONSTANT_RUN]]);;
let SOURCE_CLASS_RECS_RULES_FRESH = prove
 (`!cvs cs r envT envR g recOf out env. ALL(\cv. Env_find env(cv_name cv)=NONE)cvs /\
   source_classRecsRulesOk r envT envR g recOf cvs cs=INR out ==>
   ALL(\q. Env_find env(cv_name(FST q))=NONE)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`cvs:constant_val list`;`cs:num list`;`r:source_calls`;`envT:kenv`;`envR:kenv`;
   `g:source_class_gen`;`recOf:num->kname option`;`out:(constant_val#source_target_major#kexpr list)list`;
   `\cv. Env_find env(cv_name cv)=NONE`]SOURCE_CLASS_RECS_RULES_ALL) THEN ASM_REWRITE_TAC[]);;
let SOURCE_GEN_REC_FRESH = prove
 (`!r env p nested params tbl rd ms cvs block out. source_genRecCheck r env p nested params tbl rd ms cvs block=INR out ==>
   ALL(\q. Env_find env(cv_name(FST q))=NONE)out`,
  REWRITE_TAC[SOURCE_GEN_REC_CHECK;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS] THEN
  MESON_TAC[SOURCE_CLASS_REC_TYPES_FRESH;SOURCE_CLASS_RECS_RULES_FRESH]);;
let SOURCE_GEN_REC_LOOKUP_GROWTH = prove
 (`!r env p nested params tbl rd ms cvs block out find i. source_genRecCheck r env p nested params tbl rd ms cvs block=INR out ==>
   source_lookupGrowth env(source_consBlockRecsT find p i out env)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_RECS_LOOKUP_GROWTH THEN
  CONJ_TAC THENL [REWRITE_TAC[SOURCE_LOOKUP_GROWTH];ASM_MESON_TAC[SOURCE_GEN_REC_FRESH]]);;
let source_resolution_lookup_growth_theorems=[
 "SOURCE_LOOKUP_GROWTH_SAME_CONSTS",SOURCE_LOOKUP_GROWTH_SAME_CONSTS;
 "SOURCE_LOOKUP_GROWTH_BASE_CONS",SOURCE_LOOKUP_GROWTH_BASE_CONS;
 "SOURCE_SUM_CTORS_LOOKUP_GROWTH",SOURCE_SUM_CTORS_LOOKUP_GROWTH;
 "SOURCE_BLOCK_CTORS_LOOKUP_GROWTH",SOURCE_BLOCK_CTORS_LOOKUP_GROWTH;
 "SOURCE_CHECKED_CTORS_FRESH",SOURCE_CHECKED_CTORS_FRESH;
 "SOURCE_ACCEPTED_CTORS_LOOKUP_GROWTH",SOURCE_ACCEPTED_CTORS_LOOKUP_GROWTH;
 "SOURCE_ACCEPTED_FORMERS_LOOKUP_GROWTH",SOURCE_ACCEPTED_FORMERS_LOOKUP_GROWTH;
 "SOURCE_RECS_LOOKUP_GROWTH",SOURCE_RECS_LOOKUP_GROWTH;
 "SOURCE_CLASS_RECS_RULES_ALL",SOURCE_CLASS_RECS_RULES_ALL;
 "SOURCE_CLASS_REC_TYPES_FRESH",SOURCE_CLASS_REC_TYPES_FRESH;
 "SOURCE_CLASS_RECS_RULES_FRESH",SOURCE_CLASS_RECS_RULES_FRESH;
 "SOURCE_GEN_REC_FRESH",SOURCE_GEN_REC_FRESH;
 "SOURCE_GEN_REC_LOOKUP_GROWTH",SOURCE_GEN_REC_LOOKUP_GROWTH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION LOOKUP GROWTH VERIFIED] %s\n%!" name)source_resolution_lookup_growth_theorems;;
