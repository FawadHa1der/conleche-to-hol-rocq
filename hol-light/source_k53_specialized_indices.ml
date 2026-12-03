(* Opening the shared K53 Pi prefix preserves the actual recursive
   result-index suffix; checked closed parameters remain unchanged. *)
open Con_leche;;
open Source_result_parameter_syntax;;
open Source_field_parameter_values;;
open Source_identity_syntax;;
open Source_return_prefix;;
let SOURCE_SPECIALIZED_PI_RESULT = prove
 (`!args tele body result. LENGTH tele=LENGTH args /\
   source_instPisWith args(source_mkPis tele body)=SOME result ==>
   result=source_specializeResult args 0 body`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`args:kexpr list`;`tele:kexpr list`;`[]:kexpr list`;`body:kexpr`;`result:kexpr`]
    SOURCE_SPECIALIZED_TELESCOPE_SYNTAX) THEN
  ASM_REWRITE_TAC[SOURCE_MK_PIS;LENGTH] THEN
  SUBGOAL_THEN `source_specializeFields args []=[]` SUBST1_TAC THENL
   [MP_TAC(SPECL[`args:kexpr list`;`[]:kexpr list`]SOURCE_SPECIALIZE_FIELDS_LENGTH) THEN REWRITE_TAC[LENGTH;LENGTH_EQ_NIL];
    REWRITE_TAC[SOURCE_MK_PIS]]);;
let SOURCE_SPECIALIZE_RESULT_CLOSED = prove
 (`!args n e. source_bvarBound e=0 ==> source_specializeResult args n e=e`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_SPECIALIZE_RESULT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_SPECIALIZE_RESULT] THEN
  SUBGOAL_THEN `source_inst1 h(LENGTH(t:kexpr list)+n)e=e` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_INST1_ABOVE_BOUND THEN ASM_REWRITE_TAC[LE_0];FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;
let SOURCE_SPECIALIZE_RESULT_NAMED_APP = prove
 (`!args es n name us. source_specializeResult args n(mkAppN(EConst name us)es)=
   mkAppN(EConst name us)(MAP(source_specializeResult args n)es)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPECIALIZE_RESULT] THEN
    SUBGOAL_THEN `source_specializeResult [] n=(\e:kexpr. e)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM;SOURCE_SPECIALIZE_RESULT];REWRITE_TAC[MAP_ID]];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPECIALIZE_RESULT;SOURCE_INST_MKAPPN;SOURCE_INST1] THEN
  ASM_REWRITE_TAC[GSYM MAP_o;o_DEF;SOURCE_SPECIALIZE_RESULT;ETA_AX] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[SOURCE_SPECIALIZE_RESULT;ALL_T]);;
let SOURCE_K53_SPECIALIZED_INDICES = prove
 (`!args tele leaf result actual np name us leafName leafLevels params.
   LENGTH tele=LENGTH args /\ getAppFn leaf=EConst leafName leafLevels /\
   ALL(\e. source_bvarBound e=0)params /\
   source_instPisWith args(source_mkPis tele leaf)=SOME result /\
   source_instPisWith args(source_mkPis tele
    (mkAppN(EConst name us)(APPEND params(source_drop np(getAppArgs leaf)))))=SOME actual ==>
   actual=mkAppN(EConst name us)(APPEND params(source_drop np(getAppArgs result)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `result=source_specializeResult args 0 leaf` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_SPECIALIZED_PI_RESULT THEN EXISTS_TAC `tele:kexpr list` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `actual=source_specializeResult args 0
    (mkAppN(EConst name us)(APPEND params(source_drop np(getAppArgs leaf))))` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_SPECIALIZED_PI_RESULT THEN EXISTS_TAC `tele:kexpr list` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `MAP(source_specializeResult args 0)params=params` ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `MAP(\e:kexpr. e)params` THEN CONJ_TAC THENL
     [MATCH_MP_TAC MAP_EQ THEN ASM_MESON_TAC[ALL_MEM;SOURCE_SPECIALIZE_RESULT_CLOSED];REWRITE_TAC[MAP_ID]];ALL_TAC] THEN
  MP_TAC(SPECL[`args:kexpr list`;`leaf:kexpr`;`0`;`leafName:kname`;`leafLevels:klevel list`]
    SOURCE_SPECIALIZED_CONSTANT_HEAD_ARGS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_SPECIALIZE_RESULT_NAMED_APP;MAP_APPEND;SOURCE_DROP_MAP]);;
let source_k53_specialized_indices_theorems=[
 "SOURCE_SPECIALIZED_PI_RESULT",SOURCE_SPECIALIZED_PI_RESULT;
 "SOURCE_SPECIALIZE_RESULT_CLOSED",SOURCE_SPECIALIZE_RESULT_CLOSED;
 "SOURCE_SPECIALIZE_RESULT_NAMED_APP",SOURCE_SPECIALIZE_RESULT_NAMED_APP;
 "SOURCE_K53_SPECIALIZED_INDICES",SOURCE_K53_SPECIALIZED_INDICES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE K53 SPECIALIZED INDICES VERIFIED] %s\n%!" name)source_k53_specialized_indices_theorems;;
