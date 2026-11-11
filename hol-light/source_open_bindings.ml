(* Opening the actual source telescope constructs exact indexed bindings.
   Each new annotation is scoped at its creation depth and knows only the
   variables already present in the source list. *)
open Con_leche;;
open Source_syntax;;
open Source_frame;;
open Source_constants;;
open Source_block_telescope;;
open Source_variable_context;;
open Source_known_variables;;
open Source_bound_variables;;
let SOURCE_OPEN_BINDINGS = prove
 (`!n e vars fvs tail. source_openPisAtFvars n e(LENGTH(vars:kexpr list))=SOME(fvs,tail) /\
   source_boundVariables vars /\ source_frame(LENGTH(vars:kexpr list))e /\ source_knownVariables vars e ==>
   source_boundVariables(APPEND vars fvs) /\ source_frame(LENGTH(vars:kexpr list)+n)tail /\
   source_knownVariables(APPEND vars fvs)tail`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN
    REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN `fvs:kexpr list=[]` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[APPEND_NIL;ADD_CLAUSES] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;distinctness "option";SOURCE_OPTION_MAP_SOME;PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2(X_CHOOSE_THEN `q:kexpr list#kexpr` STRIP_ASSUME_TAC)STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `fvs=CONS(EFVar(LENGTH(vars:kexpr list))a0)(FST(q:kexpr list#kexpr))` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_FRAME_PI_PARTS](ASSUME `source_frame(LENGTH(vars:kexpr list))(EForall a0 a1)`)) THEN
  SUBGOAL_THEN `source_knownVariables vars a0 /\ source_knownVariables vars a1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_knownVariables vars(EForall a0 a1)` THEN
    REWRITE_TAC[SOURCE_KNOWN_VARIABLES;SOURCE_FVARLEAVES;MEM_APPEND] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_boundVariables(APPEND vars[EFVar(LENGTH(vars:kexpr list))a0])` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BOUND_VARIABLES_SNOC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(SUC(LENGTH(vars:kexpr list)))(source_inst1(EFVar(LENGTH(vars:kexpr list))a0)0 a1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_knownVariables(APPEND vars[EFVar(LENGTH(vars:kexpr list))a0])
    (source_inst1(EFVar(LENGTH(vars:kexpr list))a0)0 a1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_KNOWN_INSTANTIATE THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_KNOWN_APPEND THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_KNOWN_APPEND_VARIABLE THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1(EFVar(LENGTH(vars:kexpr list))a0)0 a1`;
    `APPEND vars[EFVar(LENGTH(vars:kexpr list))a0]`;`FST(q:kexpr list#kexpr)`;`SND(q:kexpr list#kexpr)`]) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_CLAUSES;PAIR;GSYM APPEND_ASSOC;APPEND;ADD_CLAUSES] THEN ASM_MESON_TAC[]);;
let SOURCE_CLOSED_OPEN_BINDINGS = prove
 (`!n e fvs tail. source_fvarRange e=0 /\ source_bvarBound e=0 /\ source_openPisAtFvars n e 0=SOME(fvs,tail) ==>
   source_boundVariables fvs /\ source_frame n tail /\ source_knownVariables fvs tail`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:num`;`e:kexpr`;`[]:kexpr list`;`fvs:kexpr list`;`tail:kexpr`] SOURCE_OPEN_BINDINGS) THEN
  ASM_REWRITE_TAC[LENGTH;APPEND;ADD_CLAUSES;SOURCE_BOUND_VARIABLES;SOURCE_NTH_OPTION;LT;distinctness "option"] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[SOURCE_KNOWN_VARIABLES;SOURCE_ZERO_RANGE_LEAVES;MEM]]);;
let source_open_bindings_theorems = [
 "SOURCE_OPEN_BINDINGS",SOURCE_OPEN_BINDINGS;
 "SOURCE_CLOSED_OPEN_BINDINGS",SOURCE_CLOSED_OPEN_BINDINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE OPEN BINDINGS VERIFIED] %s\n%!" name)source_open_bindings_theorems;;
