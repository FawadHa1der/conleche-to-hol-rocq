(* Exact record multiplicities: the preparation front only adds absent pins. *)
open Con_leche;;
open Source_prepare_front;;
let SOURCE_FRONT_EXTRA = new_recursive_definition list_RECURSION
 `(!ds. source_frontExtra [] ds=[]) /\
  (!p ps ds. source_frontExtra(CONS p ps)ds=
   let chosen=source_pick(source_preludeKey p)ds in
   match FST chosen with NONE -> CONS p(source_frontExtra ps(SND chosen))
   | SOME d -> source_frontExtra ps(SND chosen))`;;
let SOURCE_FRONT_COUNTS = prove
 (`!pre ds d. source_declCount d(APPEND(FST(source_front pre ds))(SND(source_front pre ds)))=
   source_declCount d ds+source_declCount d(source_frontExtra pre ds)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_FRONT;SOURCE_FRONT_EXTRA;FST;SND;APPEND;SOURCE_DECL_COUNT;ADD_CLAUSES];
    REPEAT GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`SND(source_pick(source_preludeKey h)ds)`;`d:kdeclaration`]) THEN
    REWRITE_TAC[SOURCE_DECL_COUNT_APPEND] THEN DISCH_TAC THEN
    MP_TAC(SPECL[`ds:kdeclaration list`;`source_preludeKey h`;`d:kdeclaration`]SOURCE_PICK_COUNT) THEN
    REWRITE_TAC[SOURCE_FRONT;SOURCE_FRONT_EXTRA;LET_DEF;LET_END_DEF;FST;SND;SOURCE_DECL_COUNT_APPEND] THEN
    STRUCT_CASES_TAC(ISPEC `FST(source_pick(source_preludeKey h)ds)`(cases "option")) THEN
    REWRITE_TAC[SOURCE_OPTION_DEFAULT;SOURCE_DECL_COUNT;distinctness "option";injectivity "option"] THENL
     [ASM_CASES_TAC `d:kdeclaration=h` THENL
       [UNDISCH_TAC `d:kdeclaration=h` THEN DISCH_THEN SUBST_ALL_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES];
      ASM_CASES_TAC `d:kdeclaration=a` THENL
       [UNDISCH_TAC `d:kdeclaration=a` THEN DISCH_THEN SUBST_ALL_TAC;
        SUBGOAL_THEN `~(a:kdeclaration=d)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC]] THEN
      ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES]]]);;
let SOURCE_FRONT_EXTRA_MEM = prove
 (`!pre ds d. MEM d(source_frontExtra pre ds) ==> MEM d pre`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_FRONT_EXTRA;MEM];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRONT_EXTRA;LET_DEF;LET_END_DEF] THEN
    STRUCT_CASES_TAC(ISPEC `FST(source_pick(source_preludeKey h)ds)`(cases "option")) THEN
    REWRITE_TAC[MEM] THEN ASM_MESON_TAC[]]);;
let SOURCE_FRONT_KEEPS = prove
 (`!pre ds d. MEM d ds ==> MEM d(APPEND(FST(source_front pre ds))(SND(source_front pre ds)))`,
  REWRITE_TAC[SOURCE_DECL_COUNT_MEM;SOURCE_FRONT_COUNTS;ADD_EQ_0] THEN MESON_TAC[]);;
let SOURCE_FRONT_PROPERTY = prove
 (`!pre ds P. ALL P pre /\ ALL P ds ==>
   ALL P(APPEND(FST(source_front pre ds))(SND(source_front pre ds)))`,
  REWRITE_TAC[GSYM ALL_MEM;SOURCE_DECL_COUNT_MEM;SOURCE_FRONT_COUNTS;ADD_EQ_0] THEN
  MESON_TAC[SOURCE_FRONT_EXTRA_MEM;GSYM SOURCE_DECL_COUNT_MEM]);;
let source_front_shape_theorems = [
 "SOURCE_FRONT_COUNTS",SOURCE_FRONT_COUNTS;
 "SOURCE_FRONT_EXTRA_MEM",SOURCE_FRONT_EXTRA_MEM;
 "SOURCE_FRONT_KEEPS",SOURCE_FRONT_KEEPS;
 "SOURCE_FRONT_PROPERTY",SOURCE_FRONT_PROPERTY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FRONT SHAPE VERIFIED] %s\n%!" name)source_front_shape_theorems;;
