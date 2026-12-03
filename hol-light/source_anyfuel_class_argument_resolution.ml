(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_full_input_resolution;;
open Source_anyfuel_prefix;;
open Source_block_telescope;;
open Source_bound_variables;;
open Source_class_argument_bindings;;
open Source_class_records;;
open Source_class_targets;;
open Source_generated_own_parameter_prefix;;
open Source_inference;;
open Source_knot;;
open Source_known_annotation_resolution;;
open Source_lambda;;
open Source_major_pin_run;;
open Source_resolution_syntax;;
open Source_target_major;;

let SOURCE_ANYFUEL_OUTSIDE_PIN_ARGS_RESOLVED = prove
 (`!mode anyFuel env vars major. source_projectionNames env /\
   ALL(source_constsResolve env)vars /\ ALL(source_knownVariables vars)(source_majorArgs major) /\
   source_majorMember major=NONE /\ source_majorPinRun(source_pureKnot mode anyFuel)env(LENGTH vars)major ==>
   ALL(source_constsResolve env)(source_majorArgs major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\e. ?ty. source_call_infer(source_pureKnot mode anyFuel)env(LENGTH(vars:kexpr list))e=INR ty)(source_majorArgs major)`
   ASSUME_TAC THENL
   [UNDISCH_TAC `source_majorPinRun(source_pureKnot mode anyFuel)env(LENGTH(vars:kexpr list))major` THEN
    ASM_REWRITE_TAC[SOURCE_MAJOR_PIN_RUN;SOURCE_TARGET_MAJOR_PINS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `source_targetPinTys(source_pureKnot mode anyFuel)env(LENGTH(vars:kexpr list))(source_majorArgs major)=INR T` MP_TAC THENL
     [ASM_MESON_TAC[SOURCE_TARGET_PIN_TYS_UNIT];REWRITE_TAC[SOURCE_TARGET_PIN_TYS_RUN] THEN SIMP_TAC[]];ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_knownVariables vars e /\
   ?ty. source_call_infer(source_pureKnot mode anyFuel)env(LENGTH(vars:kexpr list))e=INR ty` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_ANYFUEL_CORE_INPUT_RESOLVED THEN MAP_EVERY EXISTS_TAC[`mode:source_mode`;`anyFuel:num`;`LENGTH(vars:kexpr list)`;`ty:kexpr`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC SOURCE_KNOWN_ANNOTATIONS_RESOLVED THEN EXISTS_TAC `vars:kexpr list` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let SOURCE_ANYFUEL_BLOCK_CLASS_ARGS_RESOLVED = prove
 (`!mode anyFuel env vars p ctors rd ms. source_projectionNames env /\ source_boundVariables vars /\
   source_bs_nP p=LENGTH vars /\ ALL(source_constsResolve env)vars /\
   source_checkBlockClasses(source_pureKnot mode anyFuel)env p vars ctors=INR(rd,ms) ==>
   ALL(\m. ALL(source_constsResolve env)(source_majorArgs m))ms`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\m. ALL(source_knownVariables vars)(source_majorArgs m))ms` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_CLASSES_ARGS_KNOWN THEN
    MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`env:kenv`;`p:source_block_shape`;`ctors:((constant_val#num)list)list`;
      `rd:source_class_read`] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_majorPinRun(source_pureKnot mode anyFuel)env(LENGTH(vars:kexpr list)))ms` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`env:kenv`;`p:source_block_shape`;`vars:kexpr list`;
     `ctors:((constant_val#num)list)list`;`rd:source_class_read`;`ms:source_target_major list`]SOURCE_BLOCK_CLASSES_PIN_RUN) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\m. ~(source_majorMember m=NONE) ==>
   source_majorLevels m=MAP LParam(source_blockLps p) /\ source_majorArgs m=source_take(source_bs_nP p)vars)ms` ASSUME_TAC THENL
   [UNDISCH_TAC `source_checkBlockClasses(source_pureKnot mode anyFuel)env p vars ctors=INR(rd,ms)` THEN
    REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_CLASS_MAJORS_OWN_PREFIX];ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `m:source_target_major` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_CASES_TAC `source_majorMember m=NONE` THENL
   [MATCH_MP_TAC SOURCE_ANYFUEL_OUTSIDE_PIN_ARGS_RESOLVED THEN MAP_EVERY EXISTS_TAC[`mode:source_mode`;`anyFuel:num`;`vars:kexpr list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM];
    SUBGOAL_THEN `source_majorArgs m=source_take(source_bs_nP p)vars` SUBST1_TAC THENL
     [ASM_MESON_TAC[ALL_MEM];MATCH_MP_TAC SOURCE_RESOLVE_TAKE THEN FIRST_ASSUM ACCEPT_TAC]]);;
let source_anyfuel_class_argument_resolution_theorems=[
 "SOURCE_ANYFUEL_OUTSIDE_PIN_ARGS_RESOLVED",SOURCE_ANYFUEL_OUTSIDE_PIN_ARGS_RESOLVED;
 "SOURCE_ANYFUEL_BLOCK_CLASS_ARGS_RESOLVED",SOURCE_ANYFUEL_BLOCK_CLASS_ARGS_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_class_argument_resolution_theorems;;
