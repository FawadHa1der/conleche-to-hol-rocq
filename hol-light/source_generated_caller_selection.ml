(* Positional constructor generation preserves actual caller membership,
   while accepted source names supply exact generated constructor keys. *)
open Con_leche;;
open Source_generated_ctor_position;;
open Source_accepted_ctor_identity;;
let SOURCE_GENERATED_CALL_CTOR_MEMBER = prove
 (`!g rd r env p tys k j ca.
   source_classesCtors r env p tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_callClass rd k<LENGTH(source_genClasses g) /\
   source_nthOption(source_majorCtors(source_getDefault(source_genClasses g)(source_callClass rd k)source_defaultMajor))j=SOME ca ==>
   MEM(source_callCtor g rd k j)(source_getDefault(source_genCtors g)(source_callClass rd k)[])`,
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
   [ASM_REWRITE_TAC[SOURCE_CALL_CTOR] THEN ASM_MESON_TAC[SOURCE_GET_DEFAULT_NTH];ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL]]);;
let SOURCE_PASS_GENERAL_CTOR_KEYS = prove
 (`!r fe p isRec q env ms out tys rd.
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_checkBlockPass r fe p isRec=INR q /\
   source_classesNfs r env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR ms /\
   source_classesCtors r env(source_passShape q)tys rd ms 0 ms=INR out ==>
   ALL(source_keyFunctional(\x. cv_name(source_ctorVal x)))out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CLASSES_CTORS_KEY_FUNCTIONAL THEN
  MAP_EVERY EXISTS_TAC[`ms:source_target_major list`;`r:source_calls`;`env:kenv`;`source_passShape q`;
    `tys:kexpr list`;`rd:source_class_read`;`ms:source_target_major list`;`0`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CLASSES_NFS_CTOR_KEY_FUNCTIONAL THEN
  MAP_EVERY EXISTS_TAC[`source_passClasses q`;`r:source_calls`;`env:kenv`;`source_passShape q`;
    `tys:kexpr list`;`source_passTable q`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_BLOCK_PASS_CLASSES_KEY_FUNCTIONAL]);;
let source_generated_caller_selection_theorems=[
 "SOURCE_GENERATED_CALL_CTOR_MEMBER",SOURCE_GENERATED_CALL_CTOR_MEMBER;
 "SOURCE_PASS_GENERAL_CTOR_KEYS",SOURCE_PASS_GENERAL_CTOR_KEYS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED CALLER SELECTION VERIFIED] %s\n%!" name)source_generated_caller_selection_theorems;;
