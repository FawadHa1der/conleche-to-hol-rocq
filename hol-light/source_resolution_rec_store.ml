(* The final generated recursor installation keeps checked type and RHS
   support. The bare overlay and completed store have the same visible names. *)
open Con_leche;;
open Source_resolution_rec_names;;
let SOURCE_ZIP_RIGHT_ALL = prove
 (`!xs:A list. !ys:B list. !P. ALL P ys ==> ALL P(MAP SND(source_zip xs ys))`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:B list`(cases "list")) THEN
  ASM_REWRITE_TAC[SOURCE_ZIP;MAP;SND;ALL] THEN ASM_MESON_TAC[]);;
let SOURCE_STORED_RULES_RESOLVED = prove
 (`!support find cv rp m rhss. ALL(source_constsResolve support)rhss ==>
   ALL(\rl. source_constsResolve support(rr_rhs rl))(source_tgtStoredRules find cv rp m rhss)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM o_DEF;GSYM ALL_MAP;SOURCE_TGT_STORED_RULES_RHSS] THEN
  MATCH_MP_TAC SOURCE_ZIP_RIGHT_ALL THEN ASM_REWRITE_TAC[]);;
let SOURCE_INFO_REC_RESOLVED = prove
 (`!support cv mi rp rules. source_infoResolved support(CIRec cv mi rp rules) <=>
   source_constsResolve support(cv_type cv) /\ ALL(\rl. source_constsResolve support(rr_rhs rl))rules`,
  REWRITE_TAC[SOURCE_INFO_RESOLVED;toConstantVal;const_value;distinctness "option";injectivity "constant_info"] THEN MESON_TAC[]);;
let SOURCE_INSTALLED_RECS_STORED_RESOLVED = prove
 (`!rows support find p i env. source_storedResolved support env /\
   ALL(\q. source_constsResolve support(cv_type(FST q)) /\ ALL(source_constsResolve support)(SND(SND q)))rows ==>
   source_storedResolved support(source_consBlockRecsT find p i rows env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_STORED_RESOLVED_CONS THEN
  ASM_REWRITE_TAC[SOURCE_INFO_REC_RESOLVED] THEN ASM_MESON_TAC[SOURCE_STORED_RULES_RESOLVED]);;
let SOURCE_CHECKED_RECS_STORED_RESOLVED = prove
 (`!r env p ms cvs cs g recOf out find i. source_storedResolved env env /\
   ALL(\cv. source_constsResolve env(cv_type cv))cvs /\
   source_classRecsRulesOk r env(source_classFeR p ms cvs cs env)g recOf cvs cs=INR out ==>
   source_storedResolved(source_consBlockRecsT find p i out env)(source_consBlockRecsT find p i out env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_namesGrow env(source_consBlockRecsT find p i out env)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_NAMES_GROW_PRESENT;SOURCE_BLOCK_RECS_PRESENT];ALL_TAC] THEN
  SUBGOAL_THEN `source_namesGrow(source_classFeR p ms cvs cs env)(source_consBlockRecsT find p i out env)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BARE_TO_STORED_NAMES];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\q. source_constsResolve env(cv_type(FST q)))(out:(constant_val#source_target_major#kexpr list)list) /\
   ALL(\q. ALL(source_constsResolve(source_classFeR p ms cvs cs env))(SND(SND q)))out` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL[`cvs:constant_val list`;`cs:num list`;`r:source_calls`;`env:kenv`;
       `source_classFeR p ms cvs cs env`;`g:source_class_gen`;`recOf:num->kname option`;
       `out:(constant_val#source_target_major#kexpr list)list`;`env:kenv`]SOURCE_CLASS_RECS_RULES_TYPES_RESOLVED) THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL[`cvs:constant_val list`;`cs:num list`;`r:source_calls`;`env:kenv`;
       `source_classFeR p ms cvs cs env`;`g:source_class_gen`;`recOf:num->kname option`;
       `out:(constant_val#source_target_major#kexpr list)list`]SOURCE_CLASS_RECS_RULES_RESOLVED) THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_INSTALLED_RECS_STORED_RESOLVED THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_STORED_RESOLVED_GROW];
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    ASM_MESON_TAC[SOURCE_RESOLVE_NAMES_GROW]]);;
let SOURCE_GEN_REC_STORED_RESOLVED = prove
 (`!r env p nested params tbl rd ms cvs block out find i. source_storedResolved env env /\
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR out ==>
   source_storedResolved(source_consBlockRecsT find p i out env)(source_consBlockRecsT find p i out env)`,
  REWRITE_TAC[SOURCE_GEN_REC_CHECK;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS] THEN
  MESON_TAC[SOURCE_CLASS_REC_TYPES_RESOLVED;SOURCE_CHECKED_RECS_STORED_RESOLVED]);;
let source_resolution_rec_store_theorems=[
 "SOURCE_ZIP_RIGHT_ALL",SOURCE_ZIP_RIGHT_ALL;
 "SOURCE_STORED_RULES_RESOLVED",SOURCE_STORED_RULES_RESOLVED;
 "SOURCE_INFO_REC_RESOLVED",SOURCE_INFO_REC_RESOLVED;
 "SOURCE_INSTALLED_RECS_STORED_RESOLVED",SOURCE_INSTALLED_RECS_STORED_RESOLVED;
 "SOURCE_CHECKED_RECS_STORED_RESOLVED",SOURCE_CHECKED_RECS_STORED_RESOLVED;
 "SOURCE_GEN_REC_STORED_RESOLVED",SOURCE_GEN_REC_STORED_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION REC STORE VERIFIED] %s\n%!" name)source_resolution_rec_store_theorems;;
