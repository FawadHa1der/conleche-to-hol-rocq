(* Historical inference pins grade the actual canonical class parameters.
   Own classes are actual parameter variables and need no inference pin. *)
open Con_leche;;
open Source_class_argument_bindings;;
open Source_major_pin_run;;
open Source_generated_own_parameter_prefix;;
open Source_variable_checked_spine;;
open Source_class_argument_closure;;
open Source_target_major;;
open Source_class_targets;;
open Source_inference;;
open Source_lambda;;
open Source_syntax;;
open Source_bound_variables;;
open Source_crest_bindings;;
open Source_known_variables;;
open Source_block_telescope;;
open Source_rule_split;;
open Spine_model;;
open Plain_rule;;
let SOURCE_OUTSIDE_PIN_ARGS_GRADED = prove
 (`!S cval env phi rho vars r major.
   source_callsSound S cval env phi r /\ source_boundVariables vars /\
   GSat S cval env(source_variableContext vars)phi rho /\
   ALL(\e. source_bvarBound e=0 /\ source_knownVariables vars e)(source_majorArgs major) /\
   source_majorMember major=NONE /\ source_majorPinRun r env(LENGTH vars)major ==>
   ALL(\e. GradedDenoted S cval env(source_readAt(LENGTH vars)e)phi rho)(source_majorArgs major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\e. ?ty. source_call_infer r env(LENGTH(vars:kexpr list))e=INR ty)(source_majorArgs major)`
   ASSUME_TAC THENL
   [UNDISCH_TAC `source_majorPinRun r env(LENGTH(vars:kexpr list))major` THEN
    ASM_REWRITE_TAC[SOURCE_MAJOR_PIN_RUN;SOURCE_TARGET_MAJOR_PINS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `source_targetPinTys r env(LENGTH(vars:kexpr list))(source_majorArgs major)=INR T` MP_TAC THENL
     [ASM_MESON_TAC[SOURCE_TARGET_PIN_TYS_UNIT];REWRITE_TAC[SOURCE_TARGET_PIN_TYS_RUN] THEN SIMP_TAC[]];ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_bvarBound e=0 /\ source_knownVariables vars e /\
   ?ty. source_call_infer r env(LENGTH(vars:kexpr list))e=INR ty` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_VARIABLE_CHECKED_READING THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`ty:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_KNOWN_FRAME THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`i:num`;`A:kexpr`] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`i:num`;`EFVar i A`](REWRITE_RULE[SOURCE_BOUND_VARIABLES]
   (ASSUME `source_boundVariables vars`))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[injectivity "kexpr"] THEN MESON_TAC[]]);;
let SOURCE_BOUND_ARGS_GRADED = prove
 (`!vars n S cval env phi rho d. source_boundVariables vars ==>
   ALL(\e. GradedDenoted S cval env(source_readAt d e)phi rho)(source_take n vars)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ALL(\e. GradedDenoted S cval env(source_readAt d e)phi rho)vars` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM;MEM_EXISTS_EL] THEN X_GEN_TAC `e:kexpr` THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?ty. e=EFVar i ty /\ source_frame i ty /\ source_knownVariables vars ty`
     (X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC) THENL
     [ASM_MESON_TAC[SOURCE_BOUND_VARIABLES;SOURCE_NTH_OPTION_RUN];
      ONCE_REWRITE_TAC[ASSUME `e=EFVar i ty`] THEN REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;GradedDenoted]];
    REWRITE_TAC[GSYM SOURCE_RULE_TAKE] THEN ASM_MESON_TAC[RULE_ALL_TAKE_DROP]]);;
let SOURCE_BLOCK_CLASS_ARGS_GRADED = prove
 (`!S cval env phi rho vars r p ctors rd ms.
   source_callsSound S cval env phi r /\ source_boundVariables vars /\ source_bs_nP p=LENGTH vars /\
   GSat S cval env(source_variableContext vars)phi rho /\
   source_checkBlockClasses r env p vars ctors=INR(rd,ms) ==>
   ALL(\m. ALL(\e. GradedDenoted S cval env(source_readAt(LENGTH vars)e)phi rho)(source_majorArgs m))ms`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\m. ALL(source_knownVariables vars)(source_majorArgs m))ms` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_CLASSES_ARGS_KNOWN THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;
     `ctors:((constant_val#num)list)list`;`rd:source_class_read`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\m. ALL(\e. source_bvarBound e=0)(source_majorArgs m))ms` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_CLASSES_ARGS_CLOSED THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`vars:kexpr list`;
     `ctors:((constant_val#num)list)list`;`rd:source_class_read`] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[SOURCE_BOUND_VARIABLES_MEM];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_majorPinRun r env(LENGTH(vars:kexpr list)))ms` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`vars:kexpr list`;
     `ctors:((constant_val#num)list)list`;`rd:source_class_read`;`ms:source_target_major list`]SOURCE_BLOCK_CLASSES_PIN_RUN) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\m. ~(source_majorMember m=NONE) ==>
   source_majorLevels m=MAP LParam(source_blockLps p) /\ source_majorArgs m=source_take(source_bs_nP p)vars)ms`
   ASSUME_TAC THENL
   [UNDISCH_TAC `source_checkBlockClasses r env p vars ctors=INR(rd,ms)` THEN
    REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_CLASS_MAJORS_OWN_PREFIX];ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `m:source_target_major` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_CASES_TAC `source_majorMember m=NONE` THENL
   [MATCH_MP_TAC SOURCE_OUTSIDE_PIN_ARGS_GRADED THEN EXISTS_TAC `r:source_calls` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM];
    SUBGOAL_THEN `source_majorArgs m=source_take(source_bs_nP p)vars` SUBST1_TAC THENL
     [ASM_MESON_TAC[ALL_MEM];MATCH_MP_TAC SOURCE_BOUND_ARGS_GRADED THEN FIRST_ASSUM ACCEPT_TAC]]);;
let source_class_pinned_readings_theorems=[
 "SOURCE_OUTSIDE_PIN_ARGS_GRADED",SOURCE_OUTSIDE_PIN_ARGS_GRADED;
 "SOURCE_BOUND_ARGS_GRADED",SOURCE_BOUND_ARGS_GRADED;
 "SOURCE_BLOCK_CLASS_ARGS_GRADED",SOURCE_BLOCK_CLASS_ARGS_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS PINNED READINGS VERIFIED] %s\n%!" name)source_class_pinned_readings_theorems;;
