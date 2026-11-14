(* Actual constructor installation and generation checks establish parameter
   and former ranges for the exact generated context used by both loops. *)
open Con_leche;;
open Source_generator_input_runs;;
open Source_normal_pass_scope;;
open Source_pass_class_bounds;;
open Source_class_former_range;;
let SOURCE_BLOCK_PASS_CTOR_ENV_SCOPE = prove
 (`!r fe p isRec q. source_envScoped(source_flattenEnv fe) /\ source_checkBlockPass r fe p isRec=INR q ==>
   source_envScoped(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)
     (source_flattenEnv(source_passEnv q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `env1:kenv` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC SOURCE_INSTALL_BLOCK_CTORS_DECL_SCOPE THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_PASS_DECLARATION_SCOPE];
    MP_TAC(SPECL[`source_zip(source_bs_members(source_passShape q))(source_passFormers q)`;
      `r:source_calls`;`env1:kenv`;`env1:kenv`;`source_passShape q`;`(source_passCtors q,source_passSorts q)`]
      SOURCE_BLOCK_CTORS_DECL_SCOPE) THEN ASM_REWRITE_TAC[FST]]);;
let SOURCE_PASS_GENERATOR_BOUNDS = prove
 (`!r fe p isRec q env2 nested block out.
   source_envScoped(source_flattenEnv fe) /\ source_checkBlockPass r fe p isRec=INR q /\
   env2=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_genRecCheck r env2(source_passShape q)nested(source_passParams q)(source_passTable q)
     (source_passReading q)(source_passClasses q)(source_passFormers q)block=INR out ==>
   ?g stream gens.
    source_genNumParams g=source_bs_nP(source_passShape q) /\ source_genParams g=source_passParams q /\
    source_genSlots g=source_readSlots(source_passReading q) /\
    ALL(\m. ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_genNumParams g)(source_majorArgs m))(source_genClasses g) /\
    ALL(\ty. source_fvarRange ty=0)(source_genFormerTys g) /\
    source_prefixBinders g=SOME(source_genPrefix g) /\
    source_classRecTysOk r env2 g(source_blockK(source_passShape q))(source_bs_recs(source_passShape q))
      stream(source_readClasses(source_passReading q))=INR gens /\
    source_classRecsRulesOk r env2(source_classFeR(source_passShape q)(source_genClasses g)gens
      (source_readClasses(source_passReading q))env2)g
      (source_classRecOf(source_readClasses(source_passReading q))gens)gens(source_readClasses(source_passReading q))=INR out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_envScoped env2` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_PASS_CTOR_ENV_SCOPE];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\cv. source_fvarRange(cv_type cv)=0)(source_passFormers q)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
      SOURCE_BLOCK_PASS_DECLARATION_SCOPE) THEN ASM_REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env2:kenv`;`source_passShape q`;`nested:bool`;`source_passParams q`;
    `source_passTable q`;`source_passReading q`;`source_passClasses q`;`source_passFormers q`;`block:constant_info list`;
    `out:(constant_val#source_target_major#kexpr list)list`]SOURCE_GEN_REC_INPUT_RUNS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:source_class_gen`(X_CHOOSE_THEN `stream:constant_val list`
    (X_CHOOSE_THEN `gens:constant_val list` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC[`g:source_class_gen`;`stream:constant_val list`;`gens:constant_val list`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASSES_NFS_ARGS_BOUNDS THEN MAP_EVERY EXISTS_TAC[`source_passClasses q`;`r:source_calls`;
      `env2:kenv`;`MAP cv_type(source_passFormers q)`;`source_passTable q`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_BLOCK_PASS_CLASS_BOUNDS];
    ASM_MESON_TAC[SOURCE_CLASS_FORMER_TYPES_RANGE]]);;
let source_pass_generator_bounds_theorems=[
 "SOURCE_BLOCK_PASS_CTOR_ENV_SCOPE",SOURCE_BLOCK_PASS_CTOR_ENV_SCOPE;
 "SOURCE_PASS_GENERATOR_BOUNDS",SOURCE_PASS_GENERATOR_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PASS GENERATOR BOUNDS VERIFIED] %s\n%!" name)source_pass_generator_bounds_theorems;;
