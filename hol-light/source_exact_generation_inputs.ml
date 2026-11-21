(* Retain the elimination universe together with every actual generation
   input. A single executed generator supplies the concrete graph laws. *)
open Con_leche;;
open Source_generation_ready;;
open Source_accepted_ctor_identity;;
let SOURCE_PASS_GENERATOR_EXACT_BOUNDS = prove
 (`!r fe rawp isRec q env2 nested block out.
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors rawp)) /\
   source_envScoped(source_flattenEnv fe) /\ source_whnfFrames r(source_flattenEnv(source_passEnv q)) /\
   source_checkBlockPass r fe rawp isRec=INR q /\
   env2=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_genRecCheck r env2(source_passShape q)nested(source_passParams q)(source_passTable q)
     (source_passReading q)(source_passClasses q)(source_passFormers q)block=INR out ==>
   ?g stream gens. source_classesNfs r env2(source_passShape q)(MAP cv_type(source_passFormers q))(source_passTable q)
     (source_passClasses q)=INR(source_genClasses g) /\
    source_classesCtors r env2(source_passShape q)(MAP cv_type(source_passFormers q))(source_passReading q)
     (source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
    source_resultMapM(source_classFormerTy env2(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
    ALL(source_keyFunctional(\x. cv_name(source_ctorVal x)))(source_genCtors g) /\ source_generationClosed g /\
    ALL(\ty. source_fvarRange ty=0)(source_genFormerTys g) /\
    ALL(\m. ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_genNumParams g)(source_majorArgs m))(source_genClasses g) /\
    ALL(ALL(\x. source_fvarRange(source_ctorDeclared x)<=source_genNumParams g /\ source_fvarRange(source_ctorWalked x)<=source_genNumParams g))(source_genCtors g) /\
    source_genNumParams g=source_bs_nP(source_passShape q) /\ source_genParams g=source_passParams q /\
    source_genSlots g=source_readSlots(source_passReading q) /\
    source_genElim g=source_structElimLevel(source_bs_elim(source_passShape q))(source_bs_large(source_passShape q)) /\
    source_prefixBinders g=SOME(source_genPrefix g) /\
    source_classRecTysOk r env2 g(source_blockK(source_passShape q))(source_bs_recs(source_passShape q))
      stream(source_readClasses(source_passReading q))=INR gens /\
    source_classRecsRulesOk r env2(source_classFeR(source_passShape q)(source_genClasses g)gens
      (source_readClasses(source_passReading q))env2)g
      (source_classRecOf(source_readClasses(source_passReading q))gens)gens(source_readClasses(source_passReading q))=INR out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`rawp:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `env1:kenv` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`rawp:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `holes:kexpr list`
    (X_CHOOSE_THEN `before:source_nest_state`(X_CHOOSE_THEN `after:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL[`r:source_calls`;`env2:kenv`;`source_passShape q`;`nested:bool`;`source_passParams q`;
    `source_passTable q`;`source_passReading q`;`source_passClasses q`;`source_passFormers q`;`block:constant_info list`;
    `out:(constant_val#source_target_major#kexpr list)list`]SOURCE_GEN_REC_INPUT_RUNS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:source_class_gen`(X_CHOOSE_THEN `stream:constant_val list`
    (X_CHOOSE_THEN `gens:constant_val list` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC[`g:source_class_gen`;`stream:constant_val list`;`gens:constant_val list`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_PASS_GENERATED_CTORS_KEY_FUNCTIONAL THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`fe:source_full_env`;`rawp:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
      `env2:kenv`;`source_genClasses g`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_ACCEPTED_GENERATOR_CLOSED THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`source_flattenEnv fe`;`env1:kenv`;`env2:kenv`;`rawp:source_block_shape`;
    `source_passShape q`;`isRec:bool`;`source_passFormers q`;`ctx:source_nest_ctx`;`holes:kexpr list`;
    `source_passCtors q`;`source_passSorts q`;`source_passReading q`;`source_passClasses q`;`source_genClasses g`;
    `source_passTable q`;`source_genFormerTys g`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`rawp:source_block_shape`;`isRec:bool`;`q:source_block_pass`]SOURCE_BLOCK_PASS_CLOSED_TABLE) THEN
  ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_CLASS_FORMER_TYPES_RANGE THEN MAP_EVERY EXISTS_TAC[`env2:kenv`;`source_passFormers q`;`source_genClasses g`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_BLOCK_PASS_CTOR_ENV_SCOPE];
      MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`rawp:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
        SOURCE_BLOCK_PASS_DECLARATION_SCOPE) THEN ASM_REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]];
    MATCH_MP_TAC SOURCE_CLASSES_NFS_ARGS_BOUNDS THEN MAP_EVERY EXISTS_TAC[`source_passClasses q`;`r:source_calls`;`env2:kenv`;
      `MAP cv_type(source_passFormers q)`;`source_passTable q`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_BLOCK_PASS_CLASS_BOUNDS];
    MATCH_MP_TAC SOURCE_PASS_GENERATED_CTOR_RANGES THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`fe:source_full_env`;
      `rawp:source_block_shape`;`isRec:bool`;`env2:kenv`;`source_genClasses g`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_PASS_GENERATOR_EXACT_INPUTS = prove
 (`!r fe rawp isRec q env2 nested block out.
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors rawp)) /\
   source_envScoped(source_flattenEnv fe) /\ source_whnfFrames r(source_flattenEnv(source_passEnv q)) /\
   source_checkBlockPass r fe rawp isRec=INR q /\
   env2=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_genRecCheck r env2(source_passShape q)nested(source_passParams q)(source_passTable q)
     (source_passReading q)(source_passClasses q)(source_passFormers q)block=INR out ==>
   ?g stream gens. source_classesNfs r env2(source_passShape q)(MAP cv_type(source_passFormers q))(source_passTable q)
     (source_passClasses q)=INR(source_genClasses g) /\
    source_classesCtors r env2(source_passShape q)(MAP cv_type(source_passFormers q))(source_passReading q)
     (source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
    source_resultMapM(source_classFormerTy env2(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
    source_generationReady g /\
    ALL(source_keyFunctional(\x. cv_name(source_ctorVal x)))(source_genCtors g) /\
    source_genNumParams g=source_bs_nP(source_passShape q) /\ source_genParams g=source_passParams q /\
    source_genSlots g=source_readSlots(source_passReading q) /\
    source_genElim g=source_structElimLevel(source_bs_elim(source_passShape q))(source_bs_large(source_passShape q)) /\
    source_classRecTysOk r env2 g(source_blockK(source_passShape q))(source_bs_recs(source_passShape q))
      stream(source_readClasses(source_passReading q))=INR gens /\
    source_classRecsRulesOk r env2(source_classFeR(source_passShape q)(source_genClasses g)gens
      (source_readClasses(source_passReading q))env2)g
      (source_classRecOf(source_readClasses(source_passReading q))gens)gens(source_readClasses(source_passReading q))=INR out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`rawp:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `env2:kenv`;`nested:bool`;`block:constant_info list`;`out:(constant_val#source_target_major#kexpr list)list`]
    SOURCE_PASS_GENERATOR_EXACT_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:source_class_gen`(X_CHOOSE_THEN `stream:constant_val list`
    (X_CHOOSE_THEN `gens:constant_val list` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC[`g:source_class_gen`;`stream:constant_val list`;`gens:constant_val list`] THEN
  ASM_REWRITE_TAC[SOURCE_GENERATION_READY] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_PASS_PARAMETER_LENGTH];
    MATCH_MP_TAC SOURCE_ACCEPTED_PREFIX_READING_FRAMES THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env2:kenv`;`source_blockK(source_passShape q)`;`source_bs_recs(source_passShape q)`;
      `stream:constant_val list`;`source_readClasses(source_passReading q)`;`gens:constant_val list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_GEN_REC_NONEMPTY];
    ASM_MESON_TAC[SOURCE_BLOCK_PASS_SLOTS_ORDERED]]);;
let source_exact_generation_inputs_theorems=[
 "SOURCE_PASS_GENERATOR_EXACT_BOUNDS",SOURCE_PASS_GENERATOR_EXACT_BOUNDS;
 "SOURCE_PASS_GENERATOR_EXACT_INPUTS",SOURCE_PASS_GENERATOR_EXACT_INPUTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE EXACT GENERATION INPUTS VERIFIED] %s\n%!" name)source_exact_generation_inputs_theorems;;
