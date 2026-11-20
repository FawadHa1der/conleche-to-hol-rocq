(* The selected generator signature is the actual output of the ordered
   source class-former map, including the outside declaration instance. *)
open Con_leche;;
open Source_generator_input_runs;;
open Source_recorded_row_exact;;
let SOURCE_RESULT_MAPM_NTH = prove
 (`!xs:A list. !f:A->source_error+B. !ys j x.
   source_resultMapM f xs=INR ys /\ source_nthOption xs j=SOME x ==>
   ?y. source_nthOption ys j=SOME y /\ f x=INR y`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THEN
  REWRITE_TAC[SOURCE_RESULT_MAP_M;SOURCE_BIND_SUCCESS;injectivity "sum";SOURCE_NTH_OPTION_CONS;injectivity "option"] THEN
  STRIP_TAC THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_CONS]);;
let SOURCE_RESULT_MAPM_SELECTED = prove
 (`!xs:A list. !f:A->source_error+B. !ys j a b.
   source_resultMapM f xs=INR ys /\ j<LENGTH xs ==>
   f(source_getDefault xs j a)=INR(source_getDefault ys j b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`xs:A list`;`f:A->source_error+B`;`ys:B list`;`j:num`;`source_getDefault(xs:A list)j a`]
   SOURCE_RESULT_MAPM_NTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_NTH_OPTION;SOURCE_GET_DEFAULT];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_getDefault(ys:B list)j b=y` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_GET_DEFAULT_NTH];ASM_REWRITE_TAC[]]);;
let SOURCE_GENERATOR_FORMER_ORIGIN = prove
 (`!g env cvs c.
   source_resultMapM(source_classFormerTy env cvs)(source_genClasses g)=INR(source_genFormerTys g) /\
   c<LENGTH(source_genClasses g) ==>
   source_classFormerTy env cvs(source_getDefault(source_genClasses g)c source_defaultMajor)=
    INR(source_getDefault(source_genFormerTys g)c(EBVar 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`source_genClasses g`;`source_classFormerTy env cvs`;`source_genFormerTys g`;`c:num`;
   `source_defaultMajor`;`EBVar 0`]SOURCE_RESULT_MAPM_SELECTED) THEN ASM_REWRITE_TAC[]);;
let SOURCE_GENERATOR_OUTSIDE_FORMER = prove
 (`!g env cvs c cv caps.
   source_resultMapM(source_classFormerTy env cvs)(source_genClasses g)=INR(source_genFormerTys g) /\
   c<LENGTH(source_genClasses g) /\ source_majorMember(source_getDefault(source_genClasses g)c source_defaultMajor)=NONE /\
   Env_find env(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))=SOME(CIIndAll cv caps) ==>
   source_getDefault(source_genFormerTys g)c(EBVar 0)=source_instantiateLevels(cv_lparams cv)
    (source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor))(cv_type cv)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`env:kenv`;`cvs:constant_val list`;`c:num`]SOURCE_GENERATOR_FORMER_ORIGIN) THEN
  ASM_REWRITE_TAC[SOURCE_CLASS_FORMER_TY;injectivity "sum"] THEN MESON_TAC[]);;
let source_generator_former_origin_theorems=[
 "SOURCE_RESULT_MAPM_NTH",SOURCE_RESULT_MAPM_NTH;
 "SOURCE_RESULT_MAPM_SELECTED",SOURCE_RESULT_MAPM_SELECTED;
 "SOURCE_GENERATOR_FORMER_ORIGIN",SOURCE_GENERATOR_FORMER_ORIGIN;
 "SOURCE_GENERATOR_OUTSIDE_FORMER",SOURCE_GENERATOR_OUTSIDE_FORMER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATOR FORMER ORIGIN VERIFIED] %s\n%!" name)source_generator_former_origin_theorems;;
