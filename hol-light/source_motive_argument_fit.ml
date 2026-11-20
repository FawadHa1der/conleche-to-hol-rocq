(* A graded nonpoint generated motive application recovers its exact
   generated index and major fits from the fitted motive value. *)
open Con_leche;;
open Source_motive_reading_values;;
open Source_named_parameter_fit;;
open Source_rule_prefix_fit;;
let SOURCE_GENERATED_MOTIVE_FIELDS = prove
 (`!g c d fvs major ty.
   source_genMajor g c d=SOME(fvs,major) /\ source_motiveTy g c d=SOME ty /\
   source_rawFieldFrames d(MAP source_eraseFVarTys(MAP source_fvarTypeD fvs)) /\
   source_fvarRange major<=d+LENGTH fvs /\ source_bvarBound major=0 ==>
   source_readAt d ty=source_mkPis
    (APPEND(source_readFields d(MAP source_fvarTypeD fvs))[source_readAt(d+LENGTH fvs)major])
    (ESort(source_genElim g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty=source_closeTelescope(MAP source_fvarTypeD fvs)d(EForall major(ESort(source_genElim g)))` SUBST1_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_MOTIVE_TY](ASSUME `source_motiveTy g c d=SOME ty`)) THEN
    ASM_REWRITE_TAC[SOURCE_OPTION_BIND;FST;SND;injectivity "option"] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`MAP source_fvarTypeD fvs`;`d:num`;`EForall major(ESort(source_genElim g))`]
    SOURCE_READ_CLOSE_TELESCOPE_BOUNDS) THEN
  ASM_REWRITE_TAC[LENGTH_MAP;SOURCE_FVARRANGE;SOURCE_BVARBOUND;UC_MAX_LE;LE_0;PRE;LEVEL_MAX_ZERO] THEN
  REWRITE_TAC[SOURCE_MK_PIS_APPEND;SOURCE_MK_PIS;SOURCE_READ_AT;SOURCE_CLOSEN]);;
let SOURCE_GENERATED_MOTIVE_ARGUMENT_FIT = prove
 (`!g c d fvs major ty S cval env phi base target f args v.
   SetTheory S /\ source_genMajor g c d=SOME(fvs,major) /\ source_motiveTy g c d=SOME ty /\
   source_rawFieldFrames d(MAP source_eraseFVarTys(MAP source_fvarTypeD fvs)) /\
   source_fvarRange major<=d+LENGTH fvs /\ source_bvarBound major=0 /\ LENGTH args=LENGTH fvs /\
   st_mem S(interp S cval env f phi target)(interp S cval env(source_readAt d ty)phi base) /\
   source_gradedTy S cval env phi target(mkAppN f(APPEND args[v])) ==>
   source_spineFit S cval env phi base(source_readFields d(MAP source_fvarTypeD fvs))
    (MAP(\a. interp S cval env a phi target)args) /\
   st_mem S(interp S cval env v phi target)
    (interp S cval env(source_readAt(d+LENGTH fvs)major)phi
      (source_consValues(MAP(\a. interp S cval env a phi target)args)base))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_spineFit S cval env phi base
    (APPEND(source_readFields d(MAP source_fvarTypeD fvs))[source_readAt(d+LENGTH fvs)major])
    (MAP(\a. interp S cval env a phi target)(APPEND args[v]))` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_GRADED_PREFIX_FIT THEN
    MAP_EVERY EXISTS_TAC[`f:kexpr`;`[]:kexpr list`;`ESort(source_genElim g)`] THEN
    ASM_REWRITE_TAC[APPEND_NIL;LENGTH_APPEND;LENGTH;SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_GRADEDTY];
      ASM_MESON_TAC[SOURCE_GRADEDTY;ST_ISTY_NE_PT];
      MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`d:num`;`fvs:kexpr list`;`major:kexpr`;`ty:kexpr`]
       SOURCE_GENERATED_MOTIVE_FIELDS) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th->ASM_REWRITE_TAC[GSYM th])];
    ASM_SIMP_TAC[MAP_APPEND;MAP;SOURCE_SPINE_FIT_APPEND;SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP;
      SOURCE_SPINE_FIT_CONS;SOURCE_SPINE_FIT_NIL]]);;
let source_motive_argument_fit_theorems=[
 "SOURCE_GENERATED_MOTIVE_FIELDS",SOURCE_GENERATED_MOTIVE_FIELDS;
 "SOURCE_GENERATED_MOTIVE_ARGUMENT_FIT",SOURCE_GENERATED_MOTIVE_ARGUMENT_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE MOTIVE ARGUMENT FIT VERIFIED] %s\n%!" name)source_motive_argument_fit_theorems;;
