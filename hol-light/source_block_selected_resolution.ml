(* Constructor selection in the later generation environment retains the
   support derived by the historical accepted block and its exact NF table. *)
open Con_leche;;
open Source_nf_resolved_pass;;
open Source_class_ctor_type_resolution;;
open Source_class_argument_resolution;;
open Source_class_signature_resolution;;
open Source_block_context_resolution;;
open Source_pass_former_resolution;;
open Source_resolution_block_store;;
open Source_pass_parameter_bindings;;
open Source_block_seed_run;;
open Source_block_bindings;;
open Source_nest_records;;
open Source_nest_context;;
open Source_class_records;;
open Source_class_targets;;
open Source_target_major;;
open Source_knot;;
let SOURCE_DEFAULT_CLASS_CTORS_RESOLVED = prove
 (`!ms support. ALL(source_classCtorsResolved support)ms ==>
   !c. source_classCtorsResolved support(source_getDefault ms c source_defaultMajor)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC[SOURCE_GET_DEFAULT] THEN COND_CASES_TAC THENL
   [ASM_MESON_TAC[ALL_EL];REWRITE_TAC[SOURCE_CLASS_CTORS_RESOLVED;SOURCE_DEFAULT_MAJOR;SOURCE_MAJORCTORS;ALL]]);;
let SOURCE_DEFAULT_CLASS_ARGS_RESOLVED = prove
 (`!ms support. ALL(\m. ALL(source_constsResolve support)(source_majorArgs m))ms ==>
   !c. ALL(source_constsResolve support)(source_majorArgs(source_getDefault ms c source_defaultMajor))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC[SOURCE_GET_DEFAULT] THEN COND_CASES_TAC THENL
   [ASM_MESON_TAC[ALL_EL];REWRITE_TAC[SOURCE_DEFAULT_MAJOR;SOURCE_MAJORARGS;ALL]]);;
let SOURCE_GENERATED_SELECTED_SIGNATURES_RESOLVED = prove
 (`!r support env p params ctors rd classes tys tbl generated c ca out.
   source_storedResolved support support /\
   ALL(ALL(\ca. source_constsResolve support(cv_type(FST ca))))ctors /\
   ALL(\m. ALL(source_constsResolve support)(source_majorArgs m))classes /\
   ALL(source_nfResolved support)tbl /\
   source_checkBlockClasses r support p params ctors=INR(rd,classes) /\
   source_classesNfs r env p tys tbl classes=INR generated /\
   MEM ca(source_majorCtors(source_getDefault generated c source_defaultMajor)) /\
   source_classCtorOf r env p tys rd generated c ca=INR out ==>
   source_constsResolve support(source_ctorDeclared out) /\ source_constsResolve support(source_ctorWalked out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_classCtorsResolved support)classes` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_CLASS_CTORS_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`r:source_calls`;`p:source_block_shape`;`params:kexpr list`;`ctors:((constant_val#num)list)list`;`rd:source_class_read`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_classCtorsResolved support)generated` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASSES_NFS_CTORS_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`classes:source_target_major list`;`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`tbl:source_nest_ctor_nf list`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_constsResolve support(cv_type(FST(ca:constant_val#num)))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`generated:source_target_major list`;`support:kenv`]SOURCE_DEFAULT_CLASS_CTORS_RESOLVED) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(MP_TAC o SPEC `c:num`)] THEN
    REWRITE_TAC[SOURCE_CLASS_CTORS_RESOLVED;GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `ca:constant_val#num`) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\m. ALL(source_constsResolve support)(source_majorArgs m))generated` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASSES_NFS_ARGS_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`classes:source_target_major list`;`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`tbl:source_nest_ctor_nf list`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve support)(source_majorArgs(source_getDefault generated c source_defaultMajor))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`generated:source_target_major list`;`support:kenv`]SOURCE_DEFAULT_CLASS_ARGS_RESOLVED) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(MP_TAC o SPEC `c:num`) THEN REWRITE_TAC[]];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_FILTERED_CTOR_SIGNATURES_RESOLVED THEN MAP_EVERY EXISTS_TAC
   [`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
    `classes:source_target_major list`;`generated:source_target_major list`;`tbl:source_nest_ctor_nf list`;`c:num`;`ca:constant_val#num`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_block_selected_resolution_theorems=[
 "SOURCE_DEFAULT_CLASS_CTORS_RESOLVED",SOURCE_DEFAULT_CLASS_CTORS_RESOLVED;
 "SOURCE_DEFAULT_CLASS_ARGS_RESOLVED",SOURCE_DEFAULT_CLASS_ARGS_RESOLVED;
 "SOURCE_GENERATED_SELECTED_SIGNATURES_RESOLVED",SOURCE_GENERATED_SELECTED_SIGNATURES_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BLOCK SELECTED RESOLUTION VERIFIED] %s\n%!" name)source_block_selected_resolution_theorems;;
