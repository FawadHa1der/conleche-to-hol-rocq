(* Bounds of exact canonical parameters and successive specialization. *)
open Con_leche;;
open Source_syntax;;
open Source_canon;;
open Source_nest_syntax;;
open Source_nest_context;;
let SOURCE_FIND_INDEX_BOUND = prove
 (`!names:kname list. !n i. source_findIndex n names=SOME i ==> i<LENGTH names`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_FIND_INDEX;distinctness "option"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FIND_INDEX;LENGTH] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option"] THENL
   [DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[LT_SUC_LE;LE_0];ALL_TAC] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `j:num` ASSUME_TAC)
    (ISPEC `source_findIndex(n:kname)(t:kname list)`(cases "option")) THEN
  ASM_REWRITE_TAC[distinctness "option";injectivity "option"] THEN ASM_MESON_TAC[LT_SUC]);;
let SOURCE_CANON_SUB_BOUNDS = prove
 (`!names us n c vs h. source_nestCanonSub names us n c vs=SOME h ==>
   source_bvarBound h=0 /\ source_fvarRange h<=n+LENGTH names`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CANON_SUB] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_BVARBOUND;SOURCE_FVARRANGE;LE_SUC_LT;LT_ADD_LCANCEL] THEN
  ASM_MESON_TAC[SOURCE_FIND_INDEX_BOUND]);;
let SOURCE_PHS_SCOPED = prove
 (`!n d. n<=d ==> ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)(source_nestPhs n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_NEST_PHS;GSYM ALL_MEM;MEM_MAP] THEN
  X_GEN_TAC `a:kexpr` THEN DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND;LE_SUC_LT] THEN
  SUBGOAL_THEN `i<n` ASSUME_TAC THENL
   [UNDISCH_TAC `MEM i(list_of_seq(\i:num. i)n)` THEN REWRITE_TAC[MEM_EXISTS_EL;LENGTH_LIST_OF_SEQ] THEN
    MESON_TAC[EL_LIST_OF_SEQ];
    ASM_MESON_TAC[LTE_TRANS]]);;
let SOURCE_SPECIALIZE_STEP_SCOPE = prove
 (`!A B a d. source_fvarRange(EForall A B)<=d /\ source_bvarBound(EForall A B)=0 /\
   source_fvarRange a<=d /\ source_bvarBound a=0 ==>
   source_fvarRange(source_inst1 a 0 B)<=d /\ source_bvarBound(source_inst1 a 0 B)=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_bvarBound(EForall A B)<=0` MP_TAC THENL [ASM_REWRITE_TAC[LE_REFL];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_BVARBOUND;UC_MAX_LE;SOURCE_PRE_LE] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RANGE_INSTANTIATE_BOUND THEN ASM_MESON_TAC[SOURCE_FVARRANGE;UC_MAX_LE];
    MP_TAC(SPECL[`B:kexpr`;`a:kexpr`;`0`] SOURCE_BOUND_INSTANTIATE) THEN ASM_REWRITE_TAC[LE]]);;
let SOURCE_INST_PIS_SCOPED = prove
 (`!args e tail d. ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
   source_fvarRange e<=d /\ source_bvarBound e=0 /\ source_instPisWith args e=SOME tail ==>
   source_fvarRange tail<=d /\ source_bvarBound tail=0`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_INST_PIS_WITH;injectivity "option";ALL] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INST_PIS_WITH;distinctness "option";ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1 h 0 a1`;`tail:kexpr`;`d:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SOURCE_SPECIALIZE_STEP_SCOPE THEN EXISTS_TAC `a0:kexpr` THEN ASM_REWRITE_TAC[]);;
let source_crest_parameters_theorems = [
 "SOURCE_FIND_INDEX_BOUND",SOURCE_FIND_INDEX_BOUND;
 "SOURCE_CANON_SUB_BOUNDS",SOURCE_CANON_SUB_BOUNDS;
 "SOURCE_PHS_SCOPED",SOURCE_PHS_SCOPED;
 "SOURCE_SPECIALIZE_STEP_SCOPE",SOURCE_SPECIALIZE_STEP_SCOPE;
 "SOURCE_INST_PIS_SCOPED",SOURCE_INST_PIS_SCOPED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CREST PARAMETERS VERIFIED] %s\n%!" name)source_crest_parameters_theorems;;
