(* Bare and final recursor stores expose precisely the names actually
   traversed by the rule loop, including truncated and duplicate inputs. *)
open Con_leche;;
open Source_resolution_rec_checks;;
let SOURCE_RESOLVED_CONS = prove
 (`!env ci n. source_resolved(MK_env(CONS ci(env_consts env))(env_tables env))n <=> ci_name ci=n \/ source_resolved env n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RESOLVED;ENV_FIND;env_consts;find_const] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"] THEN ASM_MESON_TAC[]);;
let SOURCE_BARE_RECS_RESOLVED = prove
 (`!xs p i env n. source_resolved(source_consBlockRecsBare p i xs env)n <=>
   MEM n(MAP(\q. cv_name(FST q))xs) \/ source_resolved env n`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_BARE;SOURCE_RESOLVED_CONS;
    MAP;MEM;ci_name;toConstantVal] THEN MESON_TAC[]);;
let SOURCE_STORED_RECS_RESOLVED = prove
 (`!xs find p i env n. source_resolved(source_consBlockRecsT find p i xs env)n <=>
   MEM n(MAP(\q. cv_name(FST q))xs) \/ source_resolved env n`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T;SOURCE_RESOLVED_CONS;
    MAP;MEM;ci_name;toConstantVal] THEN MESON_TAC[]);;
let SOURCE_RECS_RULES_NAMES = prove
 (`!cvs cs r envT envR g recOf out. source_classRecsRulesOk r envT envR g recOf cvs cs=INR out ==>
   MAP(\q. cv_name(FST q))out=MAP(\q. cv_name(FST q))(source_zip cvs cs)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;SOURCE_ZIP;injectivity "sum"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[MAP];
    STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;SOURCE_ZIP;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
    REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[MAP;FST] THEN ASM_MESON_TAC[]]);;
let SOURCE_BARE_TO_STORED_NAMES = prove
 (`!r env p ms cvs cs g recOf out find i.
   source_classRecsRulesOk r env(source_classFeR p ms cvs cs env)g recOf cvs cs=INR out ==>
   source_namesGrow(source_classFeR p ms cvs cs env)(source_consBlockRecsT find p i out env)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `MAP(\q. cv_name(FST q))(out:(constant_val#source_target_major#kexpr list)list)=
    MAP(\q. cv_name(FST q))(source_zip(cvs:constant_val list)(cs:num list))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RECS_RULES_NAMES];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_NAMES_GROW;SOURCE_CLASS_FER;SOURCE_BARE_RECS_RESOLVED;SOURCE_STORED_RECS_RESOLVED;GSYM MAP_o;o_DEF;FST] THEN
  ASM_REWRITE_TAC[]);;
let source_resolution_rec_names_theorems=[
 "SOURCE_RESOLVED_CONS",SOURCE_RESOLVED_CONS;
 "SOURCE_BARE_RECS_RESOLVED",SOURCE_BARE_RECS_RESOLVED;
 "SOURCE_STORED_RECS_RESOLVED",SOURCE_STORED_RECS_RESOLVED;
 "SOURCE_RECS_RULES_NAMES",SOURCE_RECS_RULES_NAMES;
 "SOURCE_BARE_TO_STORED_NAMES",SOURCE_BARE_TO_STORED_NAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION REC NAMES VERIFIED] %s\n%!" name)source_resolution_rec_names_theorems;;
