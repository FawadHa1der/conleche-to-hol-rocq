(* Exact positional runs of the constructor elaboration loop identify the
   concrete constructor selected by the generated graph call decoder. *)
open Con_leche;;
open Source_generator_former_origin;;
open Source_generated_call_data;;
let SOURCE_CLASSES_CTORS_NTH = prove
 (`!targets r env p tys rd ms c out j major.
   source_classesCtors r env p tys rd ms c targets=INR out /\ source_nthOption targets j=SOME major ==>
   ?cs. source_nthOption out j=SOME cs /\ source_classCtorsOf r env p tys rd ms(c+j)(source_majorCtors major)=INR cs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THEN
  REWRITE_TAC[SOURCE_CLASSES_CTORS;SOURCE_BIND_SUCCESS;injectivity "sum";SOURCE_NTH_OPTION_CONS;injectivity "option";ADD_CLAUSES] THEN
  STRIP_TAC THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES]);;
let SOURCE_GENERATED_CALL_CTOR_RUN = prove
 (`!g rd r env p tys k j ca.
   source_classesCtors r env p tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_callClass rd k<LENGTH(source_genClasses g) /\
   source_nthOption(source_majorCtors(source_getDefault(source_genClasses g)(source_callClass rd k)source_defaultMajor))j=SOME ca ==>
   source_classCtorOf r env p tys rd(source_genClasses g)(source_callClass rd k)ca=INR(source_callCtor g rd k j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_genClasses g`;`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;
    `rd:source_class_read`;`source_genClasses g`;`0`;`source_genCtors g`;`source_callClass rd k`;
    `source_getDefault(source_genClasses g)(source_callClass rd k)source_defaultMajor`]SOURCE_CLASSES_CTORS_NTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_NTH_OPTION;SOURCE_GET_DEFAULT];ALL_TAC] THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `cs:source_class_ctor list` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL[`source_majorCtors(source_getDefault(source_genClasses g)(source_callClass rd k)source_defaultMajor)`;
    `source_classCtorOf r env p tys rd(source_genClasses g)(source_callClass rd k)`;`cs:source_class_ctor list`;
    `j:num`;`ca:constant_val#num`]SOURCE_RESULT_MAPM_NTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM SOURCE_CLASS_CTORS_OF];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:source_class_ctor` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_getDefault(source_genCtors g)(source_callClass rd k)[]=cs` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_GET_DEFAULT_NTH;SOURCE_NTH_OPTION];ALL_TAC] THEN
  SUBGOAL_THEN `source_callCtor g rd k j=x` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_CALL_CTOR] THEN ASM_MESON_TAC[SOURCE_GET_DEFAULT_NTH];ASM_REWRITE_TAC[]]);;
let source_generated_ctor_position_theorems=[
 "SOURCE_CLASSES_CTORS_NTH",SOURCE_CLASSES_CTORS_NTH;
 "SOURCE_GENERATED_CALL_CTOR_RUN",SOURCE_GENERATED_CALL_CTOR_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED CTOR POSITION VERIFIED] %s\n%!" name)source_generated_ctor_position_theorems;;
