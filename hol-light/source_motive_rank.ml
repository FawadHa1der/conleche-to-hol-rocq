(* Exact class-number/slot-number correspondence for the actual filtered
   motive selector. No assumption about an external slot enumeration. *)
open Con_leche;;
open Source_class_read;;
open Source_bound_variables;;
let SOURCE_FILTER_SEQUENCE_RANK = prove
 (`!n p c i. source_nthOption(FILTER p(list_of_seq(\j:num. j)n))c=SOME i ==>
   i<n /\ p i /\ c=LENGTH(FILTER p(list_of_seq(\j:num. j)i))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[list_of_seq;FILTER;SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[list_of_seq;FILTER_APPEND;FILTER] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[APPEND_NIL] THENL
   [DISCH_TAC THEN MP_TAC(ISPECL[`FILTER(p:num->bool)(list_of_seq(\j:num. j)n)`;`n:num`;`c:num`;`i:num`]SOURCE_NTH_APPEND_SINGLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [SUBGOAL_THEN `i<n /\ (p:num->bool)i /\ c=LENGTH(FILTER p(list_of_seq(\j:num. j)i))` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[];ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[LT_SUC_LE;LT_IMP_LE;LE_REFL]];
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[LT_SUC_LE;LT_IMP_LE;LE_REFL]];
    DISCH_TAC THEN SUBGOAL_THEN `i<n /\ (p:num->bool)i /\ c=LENGTH(FILTER p(list_of_seq(\j:num. j)i))` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[];ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[LT_SUC_LE;LT_IMP_LE;LE_REFL]]]);;
let SOURCE_FILTER_SEQUENCE_AT_RANK = prove
 (`!n p i. i<n /\ p i ==>
   source_nthOption(FILTER p(list_of_seq(\j:num. j)n))(LENGTH(FILTER p(list_of_seq(\j:num. j)i)))=SOME i`,
  INDUCT_TAC THENL [REWRITE_TAC[LT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[list_of_seq;FILTER_APPEND;FILTER] THEN
  ASM_CASES_TAC `i:num=n` THENL
   [UNDISCH_TAC `i:num=n` THEN DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN;LENGTH_APPEND;LENGTH;ADD_CLAUSES;LT_SUC_LE;LE_REFL;EL_APPEND;LT_REFL;SUB_REFL;EL;HD];ALL_TAC] THEN
  SUBGOAL_THEN `i:num<n` ASSUME_TAC THENL [ASM_MESON_TAC[LT_SUC_LE;LE_LT];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(FILTER(p:num->bool)(list_of_seq(\j:num. j)n))(LENGTH(FILTER p(list_of_seq(\j:num. j)i)))=SOME i` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(FILTER(p:num->bool)(list_of_seq(\j:num. j)i))<LENGTH(FILTER p(list_of_seq(\j:num. j)n))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[APPEND_NIL] THEN
  ASM_SIMP_TAC[SOURCE_NTH_OPTION_APPEND_LEFT]);;
let SOURCE_FILTER_PREDICATE_EQ = prove
 (`!xs:A list. !p q. (!x. MEM x xs ==> (p x <=> q x)) ==> FILTER p xs=FILTER q xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER;MEM] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(p:A->bool)h <=> q h` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_MOTIVE_POSITIONS_FILTER = prove
 (`!slots. source_motivePositions slots=
   FILTER(\s. source_isMotive(source_getDefault slots s source_defaultSlot))(list_of_seq(\i. i)(LENGTH slots))`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_MOTIVE_POSITIONS] THEN MATCH_MP_TAC SOURCE_FILTER_PREDICATE_EQ THEN
  X_GEN_TAC `s:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `s<LENGTH(slots:source_class_slot list)` ASSUME_TAC THENL
   [UNDISCH_TAC `MEM s(list_of_seq(\i:num. i)(LENGTH(slots:source_class_slot list)))` THEN
    REWRITE_TAC[MEM_EXISTS_EL;LENGTH_LIST_OF_SEQ] THEN ASM_MESON_TAC[EL_LIST_OF_SEQ];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION;SOURCE_GET_DEFAULT] THEN
  STRUCT_CASES_TAC(ISPEC `EL s(slots:source_class_slot list)`(cases "source_class_slot")) THEN
  REWRITE_TAC[SOURCE_IS_MOTIVE]);;
let SOURCE_MOTIVE_SLOT_RANK = prove
 (`!rd c s. source_motiveSlot rd c=SOME s ==>
   s<LENGTH(source_readSlots rd) /\ source_isMotive(source_getDefault(source_readSlots rd)s source_defaultSlot) /\
   c=LENGTH(FILTER(\i. source_isMotive(source_getDefault(source_readSlots rd)i source_defaultSlot))(list_of_seq(\i. i)s))`,
  REWRITE_TAC[SOURCE_MOTIVE_SLOT;SOURCE_MOTIVE_POSITIONS_FILTER] THEN
  MESON_TAC[SOURCE_FILTER_SEQUENCE_RANK]);;
let SOURCE_MOTIVE_SLOT_AT_RANK = prove
 (`!rd s. s<LENGTH(source_readSlots rd) /\ source_isMotive(source_getDefault(source_readSlots rd)s source_defaultSlot) ==>
   source_motiveSlot rd(LENGTH(FILTER(\i. source_isMotive(source_getDefault(source_readSlots rd)i source_defaultSlot))(list_of_seq(\i. i)s)))=SOME s`,
  REWRITE_TAC[SOURCE_MOTIVE_SLOT;SOURCE_MOTIVE_POSITIONS_FILTER] THEN
  MESON_TAC[SOURCE_FILTER_SEQUENCE_AT_RANK]);;
let source_motive_rank_theorems=[
 "SOURCE_FILTER_SEQUENCE_RANK",SOURCE_FILTER_SEQUENCE_RANK;
 "SOURCE_FILTER_SEQUENCE_AT_RANK",SOURCE_FILTER_SEQUENCE_AT_RANK;
 "SOURCE_FILTER_PREDICATE_EQ",SOURCE_FILTER_PREDICATE_EQ;
 "SOURCE_MOTIVE_POSITIONS_FILTER",SOURCE_MOTIVE_POSITIONS_FILTER;
 "SOURCE_MOTIVE_SLOT_RANK",SOURCE_MOTIVE_SLOT_RANK;
 "SOURCE_MOTIVE_SLOT_AT_RANK",SOURCE_MOTIVE_SLOT_AT_RANK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE MOTIVE RANK VERIFIED] %s\n%!" name)source_motive_rank_theorems;;
