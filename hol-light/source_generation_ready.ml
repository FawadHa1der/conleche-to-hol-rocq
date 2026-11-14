(* Syntactic prerequisites of generated dependent membership, all derived
   from the accepted source stages rather than supplied per minor. *)
open Con_leche;;
open Source_pass_slot_order;;
open Source_accepted_generator_bounds;;
open Source_checked_prefix_context;;
let SOURCE_GENERATION_READY = new_definition
 `source_generationReady g <=> source_generationClosed g /\
   LENGTH(source_genParams g)=source_genNumParams g /\
   source_prefixBinders g=SOME(source_genPrefix g) /\
   source_rawFieldFrames 0(MAP source_eraseFVarTys(source_genPrefix g)) /\
   source_slotsOrdered 0(source_genSlots g) /\
   ALL(\ty. source_fvarRange ty=0)(source_genFormerTys g) /\
   ALL(\m. ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_genNumParams g)(source_majorArgs m))(source_genClasses g) /\
   ALL(ALL(\x. source_fvarRange(source_ctorDeclared x)<=source_genNumParams g /\
      source_fvarRange(source_ctorWalked x)<=source_genNumParams g))(source_genCtors g)`;;
let SOURCE_READY_CTOR_RANGES = prove
 (`!g c x s. source_generationReady g /\ MEM x(source_getDefault(source_genCtors g)c []) ==>
   source_fvarRange(source_ctorDeclared x)<=source_genNumParams g+s /\
   source_fvarRange(source_ctorWalked x)<=source_genNumParams g+s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GENERATION_READY] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange(source_ctorDeclared x)<=source_genNumParams g /\
    source_fvarRange(source_ctorWalked x)<=source_genNumParams g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `MEM x(source_getDefault(source_genCtors g)c [])` THEN REWRITE_TAC[SOURCE_GET_DEFAULT] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[MEM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ALL(\x. source_fvarRange(source_ctorDeclared x)<=source_genNumParams g /\
      source_fvarRange(source_ctorWalked x)<=source_genNumParams g)(EL c(source_genCtors g))` ASSUME_TAC THENL
     [ASM_MESON_TAC[ALL_EL];ASM_MESON_TAC[ALL_MEM]];ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `source_genNumParams g` THEN ASM_REWRITE_TAC[LE_ADD]);;
let SOURCE_READY_MAJOR_RANGES = prove
 (`!g c s. source_generationReady g ==>
   ALL(\e. source_fvarRange e<=source_genNumParams g+s)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GENERATION_READY] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_GET_DEFAULT] THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_genNumParams g)
      (source_majorArgs(EL c(source_genClasses g)))` ASSUME_TAC THENL
     [ASM_MESON_TAC[ALL_EL];ALL_TAC] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `source_genNumParams g` THEN REWRITE_TAC[LE_ADD] THEN ASM_MESON_TAC[ALL_MEM];
    REWRITE_TAC[SOURCE_DEFAULT_MAJOR;SOURCE_MAJORARGS;ALL]]);;
let SOURCE_PASS_GENERATOR_READY = prove
 (`!r fe rawp isRec q env2 nested block out.
   source_envScoped(source_flattenEnv fe) /\ source_whnfFrames r(source_flattenEnv(source_passEnv q)) /\
   source_checkBlockPass r fe rawp isRec=INR q /\
   env2=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_genRecCheck r env2(source_passShape q)nested(source_passParams q)(source_passTable q)
     (source_passReading q)(source_passClasses q)(source_passFormers q)block=INR out ==>
   ?g stream gens. source_generationReady g /\
    source_genNumParams g=source_bs_nP(source_passShape q) /\ source_genParams g=source_passParams q /\
    source_genSlots g=source_readSlots(source_passReading q) /\
    source_classRecTysOk r env2 g(source_blockK(source_passShape q))(source_bs_recs(source_passShape q))
      stream(source_readClasses(source_passReading q))=INR gens /\
    source_classRecsRulesOk r env2(source_classFeR(source_passShape q)(source_genClasses g)gens
      (source_readClasses(source_passReading q))env2)g
      (source_classRecOf(source_readClasses(source_passReading q))gens)gens(source_readClasses(source_passReading q))=INR out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`rawp:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `env2:kenv`;`nested:bool`;`block:constant_info list`;`out:(constant_val#source_target_major#kexpr list)list`]
    SOURCE_PASS_GENERATOR_ALL_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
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
let source_generation_ready_theorems=[
 "SOURCE_READY_CTOR_RANGES",SOURCE_READY_CTOR_RANGES;
 "SOURCE_READY_MAJOR_RANGES",SOURCE_READY_MAJOR_RANGES;
 "SOURCE_PASS_GENERATOR_READY",SOURCE_PASS_GENERATOR_READY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE GENERATION READY VERIFIED] %s\n%!" name)source_generation_ready_theorems;;
