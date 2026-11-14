(* The generated motive ordinal is bounded by the actual class list. *)
open Con_leche;;
open Source_motive_rank;;
open Source_prefix_values;;
open Source_ctor_entry_keys;;
let SOURCE_FILTER_MAP_LENGTH = prove
 (`!xs:A list. !f:A->B. !p. LENGTH(FILTER(\x. p(f x))xs)=LENGTH(FILTER p(MAP f xs))`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP;FILTER;LENGTH] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH]);;
let SOURCE_CLASS_KEYS_COUNT = prove
 (`!slots. LENGTH(source_classes(SourceClassRead slots []))=LENGTH(FILTER source_isMotive slots)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_CLASSES;SOURCE_READ_SLOTS;SOURCE_FILTER_MAP;FILTER;LENGTH];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CLASSES;SOURCE_READ_SLOTS]) THEN
  STRUCT_CASES_TAC(ISPEC `h:source_class_slot`(cases "source_class_slot")) THEN
  ASM_REWRITE_TAC[SOURCE_CLASSES;SOURCE_READ_SLOTS;SOURCE_FILTER_MAP;FILTER;SOURCE_IS_MOTIVE;LENGTH]);;
let SOURCE_MOTIVE_POSITIONS_COUNT = prove
 (`!slots. LENGTH(source_motivePositions slots)=LENGTH(source_classes(SourceClassRead slots []))`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_MOTIVE_POSITIONS_FILTER;SOURCE_CLASS_KEYS_COUNT] THEN
  SUBGOAL_THEN `FILTER(\s. source_isMotive(source_getDefault slots s source_defaultSlot))(list_of_seq(\i:num. i)(LENGTH slots))=
    FILTER(\s. source_isMotive(EL s slots))(list_of_seq(\i:num. i)(LENGTH slots))` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_FILTER_PREDICATE_EQ THEN X_GEN_TAC `s:num` THEN REWRITE_TAC[SOURCE_SEQ_MEMBER] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(ISPECL[`list_of_seq(\i:num. i)(LENGTH(slots:source_class_slot list))`;
    `\i. EL i(slots:source_class_slot list)`;`source_isMotive`]SOURCE_FILTER_MAP_LENGTH) THEN
  REWRITE_TAC[SOURCE_MAP_SEQUENCE;SOURCE_VALUES_SEQ]);;
let SOURCE_GENERATED_MOTIVE_RANK_BOUND = prove
 (`!slots s key. s<LENGTH slots /\ source_getDefault slots s source_defaultSlot=SourceMotive key ==>
   LENGTH(FILTER(\i. source_isMotive(source_getDefault slots i source_defaultSlot))(list_of_seq(\i. i)s))<
   LENGTH(source_classes(SourceClassRead slots []))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`SourceClassRead slots []`;`s:num`]SOURCE_MOTIVE_SLOT_AT_RANK) THEN
  ASM_REWRITE_TAC[SOURCE_READ_SLOTS;SOURCE_IS_MOTIVE;SOURCE_MOTIVE_SLOT;SOURCE_NTH_OPTION_RUN;SOURCE_MOTIVE_POSITIONS_COUNT] THEN MESON_TAC[]);;
let source_motive_count_theorems=[
 "SOURCE_FILTER_MAP_LENGTH",SOURCE_FILTER_MAP_LENGTH;
 "SOURCE_CLASS_KEYS_COUNT",SOURCE_CLASS_KEYS_COUNT;
 "SOURCE_MOTIVE_POSITIONS_COUNT",SOURCE_MOTIVE_POSITIONS_COUNT;
 "SOURCE_GENERATED_MOTIVE_RANK_BOUND",SOURCE_GENERATED_MOTIVE_RANK_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE MOTIVE COUNT VERIFIED] %s\n%!" name)source_motive_count_theorems;;
