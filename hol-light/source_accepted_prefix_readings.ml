(* The exact successful pass and recursor stage construct a usable generated
   prefix. Its original annotation closure and erased reading frame are derived. *)
open Con_leche;;
open Source_checked_prefix_context;;
let SOURCE_PASS_PREFIX_READING_CONTEXT = prove
 (`!r fe rawp isRec q env2 nested block out.
   source_envScoped(source_flattenEnv fe) /\ source_whnfFrames r(source_flattenEnv(source_passEnv q)) /\
   source_checkBlockPass r fe rawp isRec=INR q /\
   env2=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_genRecCheck r env2(source_passShape q)nested(source_passParams q)(source_passTable q)
     (source_passReading q)(source_passClasses q)(source_passFormers q)block=INR out ==>
   ?g stream gens. source_generationClosed g /\
    source_genNumParams g=source_bs_nP(source_passShape q) /\ source_genParams g=source_passParams q /\
    source_genSlots g=source_readSlots(source_passReading q) /\
    LENGTH(source_genParams g)=source_genNumParams g /\
    source_prefixBinders g=SOME(source_genPrefix g) /\
    source_rawFieldFrames 0(MAP source_eraseFVarTys(source_genPrefix g)) /\
    source_classRecTysOk r env2 g(source_blockK(source_passShape q))(source_bs_recs(source_passShape q))
      stream(source_readClasses(source_passReading q))=INR gens /\
    source_classRecsRulesOk r env2(source_classFeR(source_passShape q)(source_genClasses g)gens
      (source_readClasses(source_passReading q))env2)g
      (source_classRecOf(source_readClasses(source_passReading q))gens)gens(source_readClasses(source_passReading q))=INR out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`rawp:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `env2:kenv`;`nested:bool`;`block:constant_info list`;`out:(constant_val#source_target_major#kexpr list)list`]
    SOURCE_PASS_GENERATOR_CLOSED) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:source_class_gen`(X_CHOOSE_THEN `stream:constant_val list`
    (X_CHOOSE_THEN `gens:constant_val list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `~(source_bs_recs(source_passShape q)=[])` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_GEN_REC_NONEMPTY];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`g:source_class_gen`;`stream:constant_val list`;`gens:constant_val list`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_PASS_PARAMETER_LENGTH];
    MATCH_MP_TAC SOURCE_ACCEPTED_PREFIX_READING_FRAMES THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env2:kenv`;`source_blockK(source_passShape q)`;`source_bs_recs(source_passShape q)`;
      `stream:constant_val list`;`source_readClasses(source_passReading q)`;`gens:constant_val list`] THEN ASM_REWRITE_TAC[]]);;
let source_accepted_prefix_readings_theorems=[
 "SOURCE_PASS_PREFIX_READING_CONTEXT",SOURCE_PASS_PREFIX_READING_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ACCEPTED PREFIX READINGS VERIFIED] %s\n%!" name)source_accepted_prefix_readings_theorems;;
