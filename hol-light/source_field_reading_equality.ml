(* Dependent field domains read equally along every fitting prefix.
   This is stronger than an equality of whole Pi values: no semantic
   function-space or proof-value inversion is used to recover domains. *)
open Con_leche;;
open Source_hole_spines;;
let SOURCE_FIELDS_EQUAL = new_recursive_definition list_RECURSION
 `(!S cval env phi rho gs. source_fieldsEqual S cval env phi rho [] gs <=> gs=[]) /\
  (!S cval env phi rho A fs gs. source_fieldsEqual S cval env phi rho(CONS A fs)gs <=>
   ?B bs. gs=CONS B bs /\ LENGTH fs=LENGTH bs /\ interp S cval env A phi rho=interp S cval env B phi rho /\
    (!x. st_mem S x(interp S cval env A phi rho) ==> source_fieldsEqual S cval env phi(vpush x rho)fs bs))`;;
let SOURCE_FIELDS_EQUAL_NIL = prove
 (`!S cval env phi rho fs. source_fieldsEqual S cval env phi rho fs [] <=> fs=[]`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `fs:kexpr list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_FIELDS_EQUAL;distinctness "list"]);;
let SOURCE_FIELDS_EQUAL_CONS = prove
 (`!S cval env phi rho A fs B bs.
   source_fieldsEqual S cval env phi rho(CONS A fs)(CONS B bs) <=>
   LENGTH fs=LENGTH bs /\ interp S cval env A phi rho=interp S cval env B phi rho /\
   (!x. st_mem S x(interp S cval env A phi rho) ==> source_fieldsEqual S cval env phi(vpush x rho)fs bs)`,
  REWRITE_TAC[SOURCE_FIELDS_EQUAL;injectivity "list"] THEN MESON_TAC[]);;
let SOURCE_FIELDS_EQUAL_LENGTH = prove
 (`!S cval env phi rho fs gs. source_fieldsEqual S cval env phi rho fs gs ==> LENGTH fs=LENGTH gs`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `fs:kexpr list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_FIELDS_EQUAL;LENGTH] THEN MESON_TAC[LENGTH]);;
let SOURCE_FIELDS_EQUAL_REFL = prove
 (`!fs S cval env phi rho. source_fieldsEqual S cval env phi rho fs fs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_FIELDS_EQUAL;SOURCE_FIELDS_EQUAL_CONS]);;
let SOURCE_FIELDS_EQUAL_SPINE = prove
 (`!fs S cval env phi rho gs. source_fieldsEqual S cval env phi rho fs gs ==>
   !xs. source_spineFit S cval env phi rho fs xs <=> source_spineFit S cval env phi rho gs xs`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_FIELDS_EQUAL] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FIELDS_EQUAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:kexpr`(X_CHOOSE_THEN `bs:kexpr list` STRIP_ASSUME_TAC)) THEN
  X_GEN_TAC `xs:V list` THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  ASM_REWRITE_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS] THEN ASM_MESON_TAC[]);;
let SOURCE_FIELDS_EQUAL_SYM = prove
 (`!fs S cval env phi rho gs. source_fieldsEqual S cval env phi rho fs gs ==>
   source_fieldsEqual S cval env phi rho gs fs`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_FIELDS_EQUAL] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[SOURCE_FIELDS_EQUAL];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FIELDS_EQUAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:kexpr`(X_CHOOSE_THEN `bs:kexpr list` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_FIELDS_EQUAL_CONS] THEN ASM_MESON_TAC[]);;
let SOURCE_FIELDS_EQUAL_TRANS = prove
 (`!fs S cval env phi rho gs hs. source_fieldsEqual S cval env phi rho fs gs /\
   source_fieldsEqual S cval env phi rho gs hs ==> source_fieldsEqual S cval env phi rho fs hs`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_FIELDS_EQUAL] THEN STRIP_TAC THEN
    UNDISCH_TAC `source_fieldsEqual S cval env phi rho gs hs` THEN
    ASM_REWRITE_TAC[SOURCE_FIELDS_EQUAL];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FIELDS_EQUAL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `B:kexpr`(X_CHOOSE_THEN `bs:kexpr list` STRIP_ASSUME_TAC)) ASSUME_TAC) THEN
  UNDISCH_TAC `source_fieldsEqual S cval env phi rho gs hs` THEN
  ASM_REWRITE_TAC[SOURCE_FIELDS_EQUAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:kexpr`(X_CHOOSE_THEN `cs:kexpr list` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`C:kexpr`;`cs:kexpr list`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `vpush x(rho:num->V)`;`bs:kexpr list`;`cs:kexpr list`]) THEN ASM_MESON_TAC[]);;
let source_field_reading_equality_theorems=[
 "SOURCE_FIELDS_EQUAL_NIL",SOURCE_FIELDS_EQUAL_NIL;
 "SOURCE_FIELDS_EQUAL_CONS",SOURCE_FIELDS_EQUAL_CONS;
 "SOURCE_FIELDS_EQUAL_LENGTH",SOURCE_FIELDS_EQUAL_LENGTH;
 "SOURCE_FIELDS_EQUAL_REFL",SOURCE_FIELDS_EQUAL_REFL;
 "SOURCE_FIELDS_EQUAL_SPINE",SOURCE_FIELDS_EQUAL_SPINE;
 "SOURCE_FIELDS_EQUAL_SYM",SOURCE_FIELDS_EQUAL_SYM;
 "SOURCE_FIELDS_EQUAL_TRANS",SOURCE_FIELDS_EQUAL_TRANS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FIELD READING EQUALITY VERIFIED] %s\n%!" name)source_field_reading_equality_theorems;;
