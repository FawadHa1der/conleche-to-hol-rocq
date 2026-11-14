(* The actual generated motive's dependent function type forces each
   applied result into the selected elimination universe. *)
open Con_leche;;
open Source_reading_telescope;;
let SOURCE_GENERATED_MOTIVE_MEMBER_READING = prove
 (`!S cval env phi rho g c d fvs major ty motive indices value.
   SetTheory S /\ source_genMajor g c d=SOME(fvs,major) /\ source_motiveTy g c d=SOME ty /\
   source_rawFieldFrames d(MAP source_eraseFVarTys(MAP source_fvarTypeD fvs)) /\
   source_fvarRange major<=d+LENGTH fvs /\ source_bvarBound major=0 /\
   st_mem S motive(interp S cval env(source_readAt d ty)phi rho) /\
   source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD fvs))indices /\
   st_mem S value(interp S cval env(source_readAt(d+LENGTH fvs)major)phi(source_consValues indices rho)) ==>
   st_mem S(st_app S(spine_apps S motive indices)value)(st_typeU S(Level_eval phi(source_genElim g)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty=source_closeTelescope(MAP source_fvarTypeD fvs)d(EForall major(ESort(source_genElim g)))` SUBST_ALL_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_MOTIVE_TY](ASSUME `source_motiveTy g c d=SOME ty`)) THEN
    ASM_REWRITE_TAC[SOURCE_OPTION_BIND;FST;SND;injectivity "option"] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`MAP source_fvarTypeD fvs`;`d:num`;`EForall major(ESort(source_genElim g))`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`motive:V`;`indices:V list`]SOURCE_GENERATED_MINOR_APPLY_READING) THEN
  ASM_REWRITE_TAC[LENGTH_MAP] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND;PRE;UC_MAX_LE;LEVEL_MAX_ZERO;LE_0];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;interp] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`interp S cval env(source_readAt(d+LENGTH(fvs:kexpr list))major)phi(source_consValues indices rho)`;
    `\v:V. st_typeU S(Level_eval phi(source_genElim g))`;`spine_apps S motive indices`;`value:V`]ST_APP_MEM_PIV_ALL) THEN
  ASM_REWRITE_TAC[SOURCE_READ_AT]);;
let SOURCE_GENERATED_MOTIVE_ISTY_READING = prove
 (`!S cval env phi rho g c d fvs major ty motive indices value.
   SetTheory S /\ source_genMajor g c d=SOME(fvs,major) /\ source_motiveTy g c d=SOME ty /\
   source_rawFieldFrames d(MAP source_eraseFVarTys(MAP source_fvarTypeD fvs)) /\
   source_fvarRange major<=d+LENGTH fvs /\ source_bvarBound major=0 /\
   st_mem S motive(interp S cval env(source_readAt d ty)phi rho) /\
   source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD fvs))indices /\
   st_mem S value(interp S cval env(source_readAt(d+LENGTH fvs)major)phi(source_consValues indices rho)) ==>
   st_IsTy S(st_app S(spine_apps S motive indices)value)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`g:source_class_gen`;`c:num`;`d:num`;
    `fvs:kexpr list`;`major:kexpr`;`ty:kexpr`;`motive:V`;`indices:V list`;`value:V`]SOURCE_GENERATED_MOTIVE_MEMBER_READING) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]);;
let source_motive_reading_values_theorems=[
 "SOURCE_GENERATED_MOTIVE_MEMBER_READING",SOURCE_GENERATED_MOTIVE_MEMBER_READING;
 "SOURCE_GENERATED_MOTIVE_ISTY_READING",SOURCE_GENERATED_MOTIVE_ISTY_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE MOTIVE READING VALUES VERIFIED] %s\n%!" name)source_motive_reading_values_theorems;;
