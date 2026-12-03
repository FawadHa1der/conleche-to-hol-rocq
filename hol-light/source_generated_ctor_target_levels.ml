(* The constructor selected from the actual generated table retains the
   original class constructor metadata and hence its precise target levels. *)
open Con_leche;;
open Source_class_ctor_order;;
open Source_block_telescope;;
open Source_class_ctor_levels;;
open Source_class_fields;;
open Source_pass_ctor_metadata;;
let SOURCE_GENERATED_SELECTED_CTOR_MEMBER = prove
 (`!r env p tys rd ms out c j x.
   source_classesCtors r env p tys rd ms 0 ms=INR out /\
   source_nthOption(source_getDefault out c [])j=SOME x ==>
   MEM(source_ctorVal x,source_ctorNumFields x)(source_majorCtors(source_getDefault ms c source_defaultMajor))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
    `ms:source_target_major list`;`out:(source_class_ctor list)list`;`c:num`]SOURCE_GENERATED_CTORS_METADATA) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `x:source_class_ctor` THEN REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL]);;
let SOURCE_PASS_SELECTED_CTOR_LEVELS = prove
 (`!r fe p isRec q env tys g rd c j x.
   source_blockLevelParams p /\ source_checkBlockPass r fe p isRec=INR q /\
   source_classesNfs r env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_classesCtors r env(source_passShape q)tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_nthOption(source_getDefault(source_genCtors g)c [])j=SOME x ==>
   source_targetCtorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)(source_ctorVal x)=
    source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[FST](SPECL[`source_genClasses g`;`c:num`;`(source_ctorVal x,source_ctorNumFields x)`]SOURCE_DEFAULT_CLASS_CTOR_LEVELS)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_PASS_GENERATED_CTOR_LEVELS THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`env:kenv`;`tys:kexpr list`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SOURCE_GENERATED_SELECTED_CTOR_MEMBER THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`source_passShape q`;`tys:kexpr list`;`rd:source_class_read`;`source_genCtors g`;`j:num`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let source_generated_ctor_target_levels_theorems=[
 "SOURCE_GENERATED_SELECTED_CTOR_MEMBER",SOURCE_GENERATED_SELECTED_CTOR_MEMBER;
 "SOURCE_PASS_SELECTED_CTOR_LEVELS",SOURCE_PASS_SELECTED_CTOR_LEVELS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED CTOR TARGET LEVELS VERIFIED] %s\n%!" name)source_generated_ctor_target_levels_theorems;;
