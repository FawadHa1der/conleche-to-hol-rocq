(* The actual parameter specialization loop preserves the original return
   as a concrete sequence of substitutions below all constructor fields. *)
open Con_leche;;
open Source_field_parameter_syntax;;
open Source_field_parameter_values;;
open Source_field_instantiation;;
open Source_return_prefix;;
open Source_canonical_index_values;;
let SOURCE_SPECIALIZE_RESULT = new_recursive_definition list_RECURSION
 `(!n e. source_specializeResult [] n e=e) /\
  (!a args n e. source_specializeResult(CONS a args)n e=
    source_specializeResult args n(source_inst1 a(LENGTH args+n)e))`;;
let SOURCE_SPECIALIZED_TELESCOPE_SYNTAX = prove
 (`!args ps fs body tail. LENGTH ps=LENGTH args /\
   source_instPisWith args(source_mkPis ps(source_mkPis fs body))=SOME tail ==>
   tail=source_mkPis(source_specializeFields args fs)(source_specializeResult args(LENGTH fs)body)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH;LENGTH_EQ_NIL;SOURCE_INST_PIS_WITH;injectivity "option"] THEN
    STRIP_TAC THEN UNDISCH_TAC `source_mkPis ps(source_mkPis fs body)=tail` THEN
    ASM_REWRITE_TAC[SOURCE_MK_PIS;SOURCE_SPECIALIZE_FIELDS;SOURCE_SPECIALIZE_RESULT] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ps:kexpr list`(cases "list")) THEN
  REWRITE_TAC[LENGTH;NOT_SUC;SUC_INJ;SOURCE_MK_PIS;SOURCE_INST_PIS_WITH] THEN STRIP_TAC THEN
  UNDISCH_TAC `source_instPisWith t(source_inst1 h 0(source_mkPis a1(source_mkPis fs body)))=SOME tail` THEN
  REWRITE_TAC[SOURCE_INST_MK_PIS;ADD_CLAUSES] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_instFields h 0(a1:kexpr list)`;`source_instFields h(LENGTH(a1:kexpr list))fs`;
   `source_inst1 h(LENGTH(a1:kexpr list)+LENGTH(fs:kexpr list))body`;`tail:kexpr`]) THEN
  ASM_REWRITE_TAC[SOURCE_INST_FIELDS_LENGTH;SOURCE_SPECIALIZE_FIELDS;SOURCE_SPECIALIZE_RESULT]);;
let SOURCE_SPECIALIZED_CTOR_RESULTS = prove
 (`!args ps fs body tail d. LENGTH ps=LENGTH args /\
   source_instPisWith args(source_mkPis ps(source_mkPis fs body))=SOME tail ==>
   source_readCtorResults d(LENGTH fs)tail=
    MAP(source_closeN d(LENGTH fs))(getAppArgs(source_specializeResult args(LENGTH fs)body))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`args:kexpr list`;`ps:kexpr list`;`fs:kexpr list`;`body:kexpr`;`tail:kexpr`]
   SOURCE_SPECIALIZED_TELESCOPE_SYNTAX) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL[`source_specializeFields args fs`;`d:num`;`source_specializeResult args(LENGTH(fs:kexpr list))body`]
   SOURCE_READ_CTOR_RESULT_MK_PIS) THEN REWRITE_TAC[SOURCE_SPECIALIZE_FIELDS_LENGTH]);;
let SOURCE_INST_CONSTANT_HEAD_ARGS = prove
 (`!e name us v k. getAppFn e=EConst name us ==>
   getAppFn(source_inst1 v k e)=EConst name us /\
   getAppArgs(source_inst1 v k e)=MAP(source_inst1 v k)(getAppArgs e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `e=mkAppN(EConst name us)(getAppArgs e)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MKAPPN_GETAPP];ALL_TAC] THEN
  SUBGOAL_THEN `source_inst1 v k e=mkAppN(EConst name us)(MAP(source_inst1 v k)(getAppArgs e))` SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)[ASSUME `e=mkAppN(EConst name us)(getAppArgs e)`] THEN
    REWRITE_TAC[SOURCE_INST_MKAPPN;SOURCE_INST1];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_MKAPPN_HEAD;SOURCE_MKAPPN_ARGS;getAppFn;getAppArgs;APPEND]);;
let SOURCE_SPECIALIZED_CONSTANT_HEAD_ARGS = prove
 (`!args e n name us. getAppFn e=EConst name us ==>
   getAppFn(source_specializeResult args n e)=EConst name us /\
   getAppArgs(source_specializeResult args n e)=MAP(source_specializeResult args n)(getAppArgs e)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `source_specializeResult [] n=(\e:kexpr. e)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM;SOURCE_SPECIALIZE_RESULT];ASM_REWRITE_TAC[MAP_ID]];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_specializeResult(CONS(h:kexpr)t)n=
    (\e:kexpr. source_specializeResult t n(source_inst1 h(LENGTH t+n)e))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;SOURCE_SPECIALIZE_RESULT];ALL_TAC] THEN
  MP_TAC(SPECL[`e:kexpr`;`name:kname`;`us:klevel list`;`h:kexpr`;`LENGTH(t:kexpr list)+n`]SOURCE_INST_CONSTANT_HEAD_ARGS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1 h(LENGTH(t:kexpr list)+n)e`;`n:num`;`name:kname`;`us:klevel list`]) THEN
  ASM_REWRITE_TAC[SOURCE_SPECIALIZE_RESULT;GSYM MAP_o;o_DEF]);;
let source_result_parameter_syntax_theorems=[
 "SOURCE_SPECIALIZED_TELESCOPE_SYNTAX",SOURCE_SPECIALIZED_TELESCOPE_SYNTAX;
 "SOURCE_SPECIALIZED_CTOR_RESULTS",SOURCE_SPECIALIZED_CTOR_RESULTS;
 "SOURCE_INST_CONSTANT_HEAD_ARGS",SOURCE_INST_CONSTANT_HEAD_ARGS;
 "SOURCE_SPECIALIZED_CONSTANT_HEAD_ARGS",SOURCE_SPECIALIZED_CONSTANT_HEAD_ARGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESULT PARAMETER SYNTAX VERIFIED] %s\n%!" name)source_result_parameter_syntax_theorems;;
