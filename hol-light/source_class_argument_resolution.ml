(* Actual full inference of canonical class parameters recovers their raw
   historical support. The ignored annotations come from the exact original
   parameter bindings, while own parameters are retained syntactically. *)
open Con_leche;;
open Source_full_input_resolution;;
open Source_known_annotation_resolution;;
open Source_class_argument_bindings;;
open Source_major_pin_run;;
open Source_generated_own_parameter_prefix;;
open Source_class_targets;;
open Source_target_major;;
open Source_class_records;;
open Source_inference;;
open Source_lambda;;
open Source_bound_variables;;
open Source_resolution_syntax;;
open Source_block_telescope;;
open Source_knot;;
let SOURCE_OUTSIDE_PIN_ARGS_RESOLVED = prove
 (`!mode env vars major. source_projectionNames env /\
   ALL(source_constsResolve env)vars /\ ALL(source_knownVariables vars)(source_majorArgs major) /\
   source_majorMember major=NONE /\ source_majorPinRun(source_core mode)env(LENGTH vars)major ==>
   ALL(source_constsResolve env)(source_majorArgs major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\e. ?ty. source_call_infer(source_core mode)env(LENGTH(vars:kexpr list))e=INR ty)(source_majorArgs major)`
   ASSUME_TAC THENL
   [UNDISCH_TAC `source_majorPinRun(source_core mode)env(LENGTH(vars:kexpr list))major` THEN
    ASM_REWRITE_TAC[SOURCE_MAJOR_PIN_RUN;SOURCE_TARGET_MAJOR_PINS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `source_targetPinTys(source_core mode)env(LENGTH(vars:kexpr list))(source_majorArgs major)=INR T` MP_TAC THENL
     [ASM_MESON_TAC[SOURCE_TARGET_PIN_TYS_UNIT];REWRITE_TAC[SOURCE_TARGET_PIN_TYS_RUN] THEN SIMP_TAC[]];ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_knownVariables vars e /\
   ?ty. source_call_infer(source_core mode)env(LENGTH(vars:kexpr list))e=INR ty` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CORE_INPUT_RESOLVED THEN MAP_EVERY EXISTS_TAC[`mode:source_mode`;`LENGTH(vars:kexpr list)`;`ty:kexpr`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC SOURCE_KNOWN_ANNOTATIONS_RESOLVED THEN EXISTS_TAC `vars:kexpr list` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_BLOCK_CLASS_ARGS_RESOLVED = prove
 (`!mode env vars p ctors rd ms. source_projectionNames env /\ source_boundVariables vars /\
   source_bs_nP p=LENGTH vars /\ ALL(source_constsResolve env)vars /\
   source_checkBlockClasses(source_core mode)env p vars ctors=INR(rd,ms) ==>
   ALL(\m. ALL(source_constsResolve env)(source_majorArgs m))ms`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\m. ALL(source_knownVariables vars)(source_majorArgs m))ms` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_CLASSES_ARGS_KNOWN THEN
    MAP_EVERY EXISTS_TAC[`source_core mode`;`env:kenv`;`p:source_block_shape`;`ctors:((constant_val#num)list)list`;
      `rd:source_class_read`] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_majorPinRun(source_core mode)env(LENGTH(vars:kexpr list)))ms` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_core mode`;`env:kenv`;`p:source_block_shape`;`vars:kexpr list`;
     `ctors:((constant_val#num)list)list`;`rd:source_class_read`;`ms:source_target_major list`]SOURCE_BLOCK_CLASSES_PIN_RUN) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\m. ~(source_majorMember m=NONE) ==>
   source_majorLevels m=MAP LParam(source_blockLps p) /\ source_majorArgs m=source_take(source_bs_nP p)vars)ms` ASSUME_TAC THENL
   [UNDISCH_TAC `source_checkBlockClasses(source_core mode)env p vars ctors=INR(rd,ms)` THEN
    REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_CLASS_MAJORS_OWN_PREFIX];ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `m:source_target_major` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_CASES_TAC `source_majorMember m=NONE` THENL
   [MATCH_MP_TAC SOURCE_OUTSIDE_PIN_ARGS_RESOLVED THEN MAP_EVERY EXISTS_TAC[`mode:source_mode`;`vars:kexpr list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM];
    SUBGOAL_THEN `source_majorArgs m=source_take(source_bs_nP p)vars` SUBST1_TAC THENL
     [ASM_MESON_TAC[ALL_MEM];MATCH_MP_TAC SOURCE_RESOLVE_TAKE THEN FIRST_ASSUM ACCEPT_TAC]]);;
let SOURCE_CLASSES_NFS_ARGS_RESOLVED = prove
 (`!ms r env p tys tbl out support.
   ALL(\m. ALL(source_constsResolve support)(source_majorArgs m))ms /\
   source_classesNfs r env p tys tbl ms=INR out ==>
   ALL(\m. ALL(source_constsResolve support)(source_majorArgs m))out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;ALL;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_FIELDS] THEN ASM_MESON_TAC[]);;
let source_class_argument_resolution_theorems=[
 "SOURCE_OUTSIDE_PIN_ARGS_RESOLVED",SOURCE_OUTSIDE_PIN_ARGS_RESOLVED;
 "SOURCE_BLOCK_CLASS_ARGS_RESOLVED",SOURCE_BLOCK_CLASS_ARGS_RESOLVED;
 "SOURCE_CLASSES_NFS_ARGS_RESOLVED",SOURCE_CLASSES_NFS_ARGS_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS ARGUMENT RESOLUTION VERIFIED] %s\n%!" name)source_class_argument_resolution_theorems;;
