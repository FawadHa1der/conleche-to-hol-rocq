(* Actual root-hole construction stores the selected former's instantiated
   annotation at the same coordinate in every later ancestor context. *)
open Con_leche;;
open Source_hole_annotations;;
open Source_positivity_stack_variables;;
open Source_recursive_group_occurrences;;
open Source_known_variables;;
open Source_block_telescope;;
open Source_recorded_row_exact;;
let SOURCE_POS_ROOT_STACK_BINDING = prove
 (`!ctx env holes prog m name cv caps.
   source_ctxFind ctx=Env_find env /\ source_nestHoles ctx=SOME holes /\
   LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx /\
   source_nthOption(source_ctxNames ctx)m=SOME name /\ Env_find env name=SOME(CIIndAll cv caps) ==>
   ?ty. source_instPisWith(source_ctxParams ctx)(cv_type cv)=SOME ty /\
    source_nthOption(source_posStackVariables ctx prog(APPEND(source_ctxParams ctx)holes))
     (source_ctxNumParams ctx+m)=SOME(EFVar(source_ctxNumParams ctx+m)ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `m<LENGTH(source_ctxNames ctx)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_nthOption(source_ctxNames ctx)m=SOME name`) THEN REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_getDefault(source_ctxNames ctx)m NAnon=name` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GET_DEFAULT_NTH THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`holes:kexpr list`;`m:num`]SOURCE_HOLE_ANNOTATION) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv':constant_val`(X_CHOOSE_THEN `caps':ind_caps`(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(cv':constant_val)=cv` SUBST_ALL_TAC THENL
   [MP_TAC(ASSUME `source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon)=SOME(CIIndAll cv' caps')`) THEN
    REWRITE_TAC[ASSUME `source_ctxFind ctx=Env_find env`;ASSUME `source_getDefault(source_ctxNames ctx)m NAnon=name`;
     ASSUME `Env_find env name=SOME(CIIndAll cv caps)`;injectivity "option";injectivity "constant_info"] THEN MESON_TAC[];ALL_TAC] THEN
  EXISTS_TAC `ty:kexpr` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(APPEND(source_ctxParams ctx)holes)(source_ctxNumParams ctx+m)=
    SOME(EFVar(source_ctxNumParams ctx+m)ty)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_NTH_APPEND_SPLIT;ASSUME `LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx`;
     GSYM NOT_LE;LE_ADD;ADD_SUB2] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[SOURCE_POS_STACK_VARIABLES] THEN
  TRANS_TAC EQ_TRANS `source_nthOption(APPEND(source_ctxParams ctx)holes)(source_ctxNumParams ctx+m)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NTH_OPTION_APPEND_LEFT THEN
    MP_TAC(ASSUME `source_nthOption(APPEND(source_ctxParams ctx)holes)(source_ctxNumParams ctx+m)=
      SOME(EFVar(source_ctxNumParams ctx+m)ty)`) THEN REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;
let source_positivity_root_stack_binding_theorems=["SOURCE_POS_ROOT_STACK_BINDING",SOURCE_POS_ROOT_STACK_BINDING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY ROOT STACK BINDING VERIFIED] %s\n%!" name)source_positivity_root_stack_binding_theorems;;
