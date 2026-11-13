(* The universe equality checked by source block recognition is retained
   for every assembled member and constructor, including grouped blocks. *)
open Con_leche;;
open Source_block_level_lists;;
let SOURCE_BLOCK_LEVEL_PARAMS = new_definition
 `source_blockLevelParams p <=>
  ALL(\ms. cv_lparams(source_ms_cvT ms)=source_blockLps p /\
   ALL(\c:constant_val#num. cv_lparams(FST c)=source_blockLps p)(source_ms_ctors ms))(source_bs_members p)`;;
let SOURCE_ASSEMBLED_BLOCK_LEVEL_PARAMS = prove
 (`!cv cvs ns css rs np elim s large prop.
   LENGTH ns=LENGTH(CONS cv cvs) /\ LENGTH css=LENGTH(CONS cv cvs) /\
   ALL(\v. cv_lparams v=cv_lparams cv)(CONS cv cvs) /\
   ALL(ALL(\c:constant_val#num. cv_lparams(FST c)=cv_lparams cv))css ==>
   source_blockLevelParams(SourceBlockShape
    (MAP(\a. SourceMemberShape(FST(FST a))(SND(FST a))(SND a))
      (source_zip(source_zip(CONS cv cvs)ns)css))rs np elim s large prop)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_BLOCK_LEVEL_PARAMS;SOURCE_MEMBER_ASSEMBLY_LPS;SOURCE_BS_MEMBERS] THEN
  MATCH_MP_TAC SOURCE_MEMBER_ASSEMBLY_LEVELS THEN ASM_REWRITE_TAC[]);;
let SOURCE_RECOGNIZED_PARTS_LEVEL_PARAMS = prove
 (`!np block p cv cvs cs cvR raw rest ns.
   source_blockSplit block=SOME(CONS cv cvs,cs,CONS(cvR,raw)rest) /\
   source_blockMemberCounts np(LENGTH(CONS cv cvs))(LENGTH cs)(MAP cv_name(CONS cv cvs))
     (CONS(cvR,raw)rest)0(CONS cv cvs)=SOME ns /\
   source_blockShape np block=SOME p ==> source_blockLevelParams p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(ns:num list)=LENGTH(CONS(cv:constant_val)cvs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_MEMBER_COUNTS_LENGTH];ALL_TAC] THEN
  UNDISCH_TAC `source_blockShape np block=SOME p` THEN
  ASM_REWRITE_TAC[SOURCE_BLOCK_SHAPE;LET_DEF;LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL;FST;SND]) THEN
  SUBGOAL_THEN `ALL(ALL(\c:constant_val#num. cv_lparams(FST c)=cv_lparams cv))
    (source_blockGroups(MAP cv_name(CONS cv cvs))(cv_lparams cv)np(LENGTH(CONS cv cvs))
      (MAP(\c:constant_val#num#num. (FST c,SND(SND c)))cs))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_GROUPS_ALL THEN REWRITE_TAC[ALL_MAP;o_DEF;FST] THEN
    ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  SUBGOAL_THEN `!rs elim s large prop. source_blockLevelParams(SourceBlockShape
    (MAP(\a. SourceMemberShape(FST(FST a))(SND(FST a))(SND a))
      (source_zip(source_zip(CONS cv cvs)ns)
       (source_blockGroups(MAP cv_name(CONS cv cvs))(cv_lparams cv)np(LENGTH(CONS cv cvs))
         (MAP(\c:constant_val#num#num. (FST c,SND(SND c)))cs))))rs np elim s large prop)` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_ASSEMBLED_BLOCK_LEVEL_PARAMS THEN
    ASM_REWRITE_TAC[SOURCE_BLOCK_GROUPS_LENGTH;ALL] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `cv_lparams cvR`(cases "list")) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[injectivity "option"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LENGTH;NOT_SUC]);;
let SOURCE_BLOCK_LEVELS_CTOR = prove
 (`!p ms c. source_blockLevelParams p /\ MEM ms(source_bs_members p) /\ MEM c(source_ms_ctors ms) ==>
   cv_lparams(FST c)=source_blockLps p`,
  REWRITE_TAC[SOURCE_BLOCK_LEVEL_PARAMS;GSYM ALL_MEM] THEN MESON_TAC[]);;
let source_block_levels_theorems=[
 "SOURCE_ASSEMBLED_BLOCK_LEVEL_PARAMS",SOURCE_ASSEMBLED_BLOCK_LEVEL_PARAMS;
 "SOURCE_RECOGNIZED_PARTS_LEVEL_PARAMS",SOURCE_RECOGNIZED_PARTS_LEVEL_PARAMS;
 "SOURCE_BLOCK_LEVELS_CTOR",SOURCE_BLOCK_LEVELS_CTOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK LEVELS VERIFIED] %s\n%!" name)source_block_levels_theorems;;
