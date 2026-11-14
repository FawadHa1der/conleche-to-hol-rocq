(* Relate list-prefix motive counts to the exact numeric selector used by
   generated contexts. *)
open Con_leche;;
open Source_slot_reader_order;;
open Source_motive_count;;
let SOURCE_TAKE_ENTRY = prove
 (`!n xs:A list. !i. i<n /\ n<=LENGTH xs ==> EL i(source_take n xs)=EL i xs`,
  INDUCT_TAC THENL [REWRITE_TAC[LT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:A list`(cases "list")) THEN
  REWRITE_TAC[LENGTH;LE_0;NOT_SUC;LE_SUC] THEN
  STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
  ASM_REWRITE_TAC[SOURCE_TAKE;NOT_SUC;SUC_SUB1;EL;HD;TL;LT_SUC;LE_SUC] THEN ASM_MESON_TAC[]);;
let SOURCE_SEQUENCE_TAKE = prove
 (`!xs:A list. !n def. n<=LENGTH xs ==>
   MAP(\i. source_getDefault xs i def)(list_of_seq(\i:num. i)n)=source_take n xs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LIST_EQ;LENGTH_MAP;LENGTH_LIST_OF_SEQ] THEN
  ASM_SIMP_TAC[SOURCE_TAKE_LENGTH_EQ] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `i<LENGTH(xs:A list)` ASSUME_TAC THENL [ASM_MESON_TAC[LTE_TRANS];ALL_TAC] THEN
  ASM_SIMP_TAC[EL_MAP;LENGTH_LIST_OF_SEQ;EL_LIST_OF_SEQ;SOURCE_GET_DEFAULT;SOURCE_TAKE_ENTRY]);;
let SOURCE_MOTIVE_PREFIX_COUNT = prove
 (`!slots i. i<=LENGTH slots ==>
   LENGTH(FILTER(\s. source_isMotive(source_getDefault slots s source_defaultSlot))(list_of_seq(\j:num. j)i))=
   LENGTH(FILTER source_isMotive(source_take i slots))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL[`list_of_seq(\j:num. j)i`;`\s. source_getDefault(slots:source_class_slot list)s source_defaultSlot`;
    `source_isMotive`]SOURCE_FILTER_MAP_LENGTH) THEN BETA_TAC THEN
  ASM_SIMP_TAC[SOURCE_SEQUENCE_TAKE]);;
let SOURCE_FILTER_SEQUENCE_COUNT_MONO = prove
 (`!n p:num->bool. !m. m<=n ==>
   LENGTH(FILTER p(list_of_seq(\i:num. i)m))<=LENGTH(FILTER p(list_of_seq(\i:num. i)n))`,
  INDUCT_TAC THENL [REWRITE_TAC[LE] THEN MESON_TAC[LE_REFL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `m=SUC n` THENL [ASM_REWRITE_TAC[LE_REFL];ALL_TAC] THEN
  SUBGOAL_THEN `m<=n` ASSUME_TAC THENL [ASM_MESON_TAC[LE_LT;LT_SUC_LE];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(FILTER(p:num->bool)(list_of_seq(\i:num. i)m))<=LENGTH(FILTER p(list_of_seq(\i:num. i)n))` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[list_of_seq;FILTER_APPEND;FILTER] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_CLAUSES] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `LENGTH(FILTER(p:num->bool)(list_of_seq(\i:num. i)n))` THEN
  ASM_REWRITE_TAC[LE;LE_REFL]);;
let SOURCE_ORDERED_MINOR_PREFIX = prove
 (`!slots n i c ctor ihs. source_slotsOrdered n slots /\ source_nthOption slots i=SOME(SourceMinor c ctor ihs) ==>
   c<n+LENGTH(FILTER source_isMotive(source_take i slots))`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `h:source_class_slot`(cases "source_class_slot")) THEN
  STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
  REWRITE_TAC[SOURCE_SLOTS_ORDERED;SOURCE_NTH_OPTION_CONS;SOURCE_TAKE;SOURCE_TAKE_ZERO;NOT_SUC;SUC_SUB1;
    distinctness "source_class_slot";injectivity "option";injectivity "source_class_slot";FILTER;SOURCE_IS_MOTIVE;LENGTH;ADD_CLAUSES] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[ADD_CLAUSES]);;
let source_slot_prefix_count_theorems=[
 "SOURCE_TAKE_ENTRY",SOURCE_TAKE_ENTRY;
 "SOURCE_SEQUENCE_TAKE",SOURCE_SEQUENCE_TAKE;
 "SOURCE_MOTIVE_PREFIX_COUNT",SOURCE_MOTIVE_PREFIX_COUNT;
 "SOURCE_FILTER_SEQUENCE_COUNT_MONO",SOURCE_FILTER_SEQUENCE_COUNT_MONO;
 "SOURCE_ORDERED_MINOR_PREFIX",SOURCE_ORDERED_MINOR_PREFIX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SLOT PREFIX COUNT VERIFIED] %s\n%!" name)source_slot_prefix_count_theorems;;
