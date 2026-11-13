(* Successful recognition itself supplies the shared universe parameters;
   later constructor proofs do not assume an unchecked metadata equality. *)
open Con_leche;;
open Source_block_levels;;
let SOURCE_RECOGNIZED_BLOCK_LEVEL_PARAMS = prove
 (`!np block p. source_blockShape np block=SOME p ==> source_blockLevelParams p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `source_blockSplit block`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `parts:constant_val list#(constant_val#num#num)list#(constant_val#num#num#rec_rule list)list` ASSUME_TAC)) THENL
   [UNDISCH_TAC `source_blockShape np block=SOME p` THEN ASM_REWRITE_TAC[SOURCE_BLOCK_SHAPE;distinctness "option";PAIR_EQ;distinctness "list"];ALL_TAC] THEN
  MP_TAC(ISPEC `parts:constant_val list#(constant_val#num#num)list#(constant_val#num#num#rec_rule list)list`(cases "prod")) THEN
  DISCH_THEN(X_CHOOSE_THEN `cvTs:constant_val list`(X_CHOOSE_THEN `crs:(constant_val#num#num)list#(constant_val#num#num#rec_rule list)list` SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `crs:(constant_val#num#num)list#(constant_val#num#num#rec_rule list)list`(cases "prod")) THEN
  DISCH_THEN(X_CHOOSE_THEN `cs:(constant_val#num#num)list`(X_CHOOSE_THEN `rs:(constant_val#num#num#rec_rule list)list` SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `cvTs:constant_val list`(cases "list")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `cvs:constant_val list` SUBST_ALL_TAC))) THENL
   [UNDISCH_TAC `source_blockShape np block=SOME p` THEN ASM_REWRITE_TAC[SOURCE_BLOCK_SHAPE;distinctness "option";PAIR_EQ;distinctness "list"];ALL_TAC] THEN
  MP_TAC(ISPEC `rs:(constant_val#num#num#rec_rule list)list`(cases "list")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `rc:constant_val#num#num#rec_rule list`(X_CHOOSE_THEN `rest:(constant_val#num#num#rec_rule list)list` SUBST_ALL_TAC))) THENL
   [UNDISCH_TAC `source_blockShape np block=SOME p` THEN ASM_REWRITE_TAC[SOURCE_BLOCK_SHAPE;distinctness "option";PAIR_EQ;distinctness "list"];ALL_TAC] THEN
  MP_TAC(ISPEC `rc:constant_val#num#num#rec_rule list`(cases "prod")) THEN
  DISCH_THEN(X_CHOOSE_THEN `cvR:constant_val`(X_CHOOSE_THEN `raw:num#num#rec_rule list` SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `source_blockMemberCounts np(LENGTH(CONS cv cvs))(LENGTH(cs:(constant_val#num#num)list))(MAP cv_name(CONS cv cvs))
    (CONS(cvR,raw)rest)0(CONS cv cvs)`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ns:num list` ASSUME_TAC)) THENL
   [UNDISCH_TAC `source_blockShape np block=SOME p` THEN
    ASM_REWRITE_TAC[SOURCE_BLOCK_SHAPE;LET_DEF;LET_END_DEF;distinctness "option"];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_RECOGNIZED_PARTS_LEVEL_PARAMS THEN
  MAP_EVERY EXISTS_TAC[`np:num`;`block:constant_info list`;`cv:constant_val`;`cvs:constant_val list`;
    `cs:(constant_val#num#num)list`;`cvR:constant_val`;`raw:num#num#rec_rule list`;
    `rest:(constant_val#num#num#rec_rule list)list`;`ns:num list`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_RECOGNIZED_CTOR_LEVEL_PARAMS = prove
 (`!np block p ms c. source_blockShape np block=SOME p /\
   MEM ms(source_bs_members p) /\ MEM c(source_ms_ctors ms) ==>
   cv_lparams(FST c)=source_blockLps p`,
  MESON_TAC[SOURCE_RECOGNIZED_BLOCK_LEVEL_PARAMS;SOURCE_BLOCK_LEVELS_CTOR]);;
let source_recognized_levels_theorems=[
 "SOURCE_RECOGNIZED_BLOCK_LEVEL_PARAMS",SOURCE_RECOGNIZED_BLOCK_LEVEL_PARAMS;
 "SOURCE_RECOGNIZED_CTOR_LEVEL_PARAMS",SOURCE_RECOGNIZED_CTOR_LEVEL_PARAMS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECOGNIZED LEVELS VERIFIED] %s\n%!" name)source_recognized_levels_theorems;;
