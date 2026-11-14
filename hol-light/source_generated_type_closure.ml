(* Generated motive and ordinary minor binder types are closed before
   abstraction whenever their actual original signatures are closed. *)
open Con_leche;;
open Source_generated_closure;;
open Source_motive_depth;;
open Source_ordinary_depth;;
let SOURCE_GEN_MAJOR_BVAR_CLOSED = prove
 (`!g c d fvs major. source_genMajor g c d=SOME(fvs,major) /\
   source_bvarBound(source_getDefault(source_genFormerTys g)c(EBVar 0))=0 /\
   ALL(\a. source_bvarBound a=0)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   ALL(\a. source_bvarBound a=0)(MAP source_fvarTypeD fvs) /\ source_bvarBound major=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`d:num`;`fvs:kexpr list`;`major:kexpr`]SOURCE_GEN_MAJOR_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `tail:kexpr`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_bvarBound tail=0` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INST_PIS_BVAR_CLOSED THEN
    MAP_EVERY EXISTS_TAC[`source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)`;
      `source_getDefault(source_genFormerTys g)c(EBVar 0)`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. source_bvarBound a=0)(MAP source_fvarTypeD fvs) /\ ALL(\a. source_bvarBound a=0)fvs /\ source_bvarBound body=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_OPEN_BVAR_CLOSED THEN
    MAP_EVERY EXISTS_TAC[`source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor)`;`tail:kexpr`;`d:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_APPS_BVAR_CLOSED THEN ASM_REWRITE_TAC[SOURCE_BVARBOUND;ALL_APPEND]);;
let SOURCE_MOTIVE_BVAR_CLOSED = prove
 (`!g c d ty. source_motiveTy g c d=SOME ty /\
   source_bvarBound(source_getDefault(source_genFormerTys g)c(EBVar 0))=0 /\
   ALL(\a. source_bvarBound a=0)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   source_bvarBound ty=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[SOURCE_MOTIVE_TY;SOURCE_OPTION_BIND_SOME;EXISTS_PAIR_THM;FST;SND;injectivity "option"]
    (ASSUME `source_motiveTy g c d=SOME ty`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `major:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ty=source_closeTelescope(MAP source_fvarTypeD fvs)d(EForall major(ESort(source_genElim g)))` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`d:num`;`fvs:kexpr list`;`major:kexpr`]SOURCE_GEN_MAJOR_BVAR_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_TELESCOPE_BVAR_CLOSED THEN
  ASM_REWRITE_TAC[SOURCE_BVARBOUND;PRE;LEVEL_MAX_ZERO]);;
let SOURCE_ORDINARY_RESULT_BVAR_CLOSED = prove
 (`!g c x fvs res. ALL(\a. source_bvarBound a=0)fvs /\ source_bvarBound res=0 /\
   ALL(\a. source_bvarBound a=0)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   source_bvarBound(source_ordinaryConclusion g c x fvs res)=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_ORDINARY_CONCLUSION] THEN
  MATCH_MP_TAC SOURCE_APPS_BVAR_CLOSED THEN REWRITE_TAC[SOURCE_MOT_VAR;SOURCE_SLOT_VAR;SOURCE_BVARBOUND;ALL_APPEND;ALL] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM SOURCE_RULE_DROP] THEN ASM_MESON_TAC[RULE_ALL_TAKE_DROP;SOURCE_APP_ARGS_BVAR_CLOSED];
    MATCH_MP_TAC SOURCE_APPS_BVAR_CLOSED THEN ASM_REWRITE_TAC[SOURCE_BVARBOUND;ALL_APPEND]]);;
let SOURCE_ORDINARY_MINOR_BVAR_CLOSED = prove
 (`!g c x d ty. source_minorTy g c x d=SOME ty /\ ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) /\
   source_bvarBound(source_ctorDeclared x)=0 /\
   ALL(\a. source_bvarBound a=0)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   source_bvarBound ty=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`d:num`;`ty:kexpr`]SOURCE_ORDINARY_MINOR_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `res:kexpr`(X_CHOOSE_THEN `ws:kexpr list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `ALL(\a. source_bvarBound a=0)(MAP source_fvarTypeD fvs) /\ ALL(\a. source_bvarBound a=0)fvs /\ source_bvarBound res=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_OPEN_BVAR_CLOSED THEN MAP_EVERY EXISTS_TAC[`source_ctorNumFields x`;`source_ctorDeclared x`;`d:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_TELESCOPE_BVAR_CLOSED THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_ORDINARY_RESULT_BVAR_CLOSED THEN ASM_REWRITE_TAC[]);;
let source_generated_type_closure_theorems=[
 "SOURCE_GEN_MAJOR_BVAR_CLOSED",SOURCE_GEN_MAJOR_BVAR_CLOSED;
 "SOURCE_MOTIVE_BVAR_CLOSED",SOURCE_MOTIVE_BVAR_CLOSED;
 "SOURCE_ORDINARY_RESULT_BVAR_CLOSED",SOURCE_ORDINARY_RESULT_BVAR_CLOSED;
 "SOURCE_ORDINARY_MINOR_BVAR_CLOSED",SOURCE_ORDINARY_MINOR_BVAR_CLOSED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE GENERATED TYPE CLOSURE VERIFIED] %s\n%!" name)source_generated_type_closure_theorems;;
