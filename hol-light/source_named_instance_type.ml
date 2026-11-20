(* The exact instantiated remainder of a named declared telescope is a
   graded type at fitting actual parameter values. *)
open Con_leche;;
open Source_instance_type_grading;;
open Source_instance_type_reading;;
open Source_telescope_context;;
open Graded_kernel;;
let SOURCE_NAMED_INSTANCE_TYPED = prove
 (`!S cval env n ci ks us ps raw args ty d phi rho.
   GradedEnvModel S env cval /\ Env_find env n=SOME ci /\
   cv_lparams(toConstantVal ci)=ks /\ LENGTH ks=LENGTH us /\
   cv_type(toConstantVal ci)=source_mkPis ps raw /\
   source_closedWithParams ks(cv_type(toConstantVal ci)) /\ LENGTH ps=LENGTH args /\
   source_instPisWith args(source_instantiateLevels ks us(cv_type(toConstantVal ci)))=SOME ty /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
   ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)args /\
   source_spineFit S cval env(Level_substFn phi ks us)rho ps
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)args) ==>
   source_gradedTy S cval env phi rho(source_readAt d ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_gradedTy S cval env(Level_substFn phi ks us)rho(source_mkPis ps raw)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`n:kname`;`ci:constant_info`;
      `phi:kname->num`;`rho:num->V`;`us:klevel list`]GEM_TYPE) THEN
    ASM_REWRITE_TAC[GRADED_INSTL;INTERP_INSTL;SOURCE_GRADEDTY] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_gradedTy S cval env(Level_substFn phi ks us)
    (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)rho)raw` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GRADED_TELESCOPE_TAIL THEN EXISTS_TAC `ps:kexpr list` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`args:kexpr list`;`cv_type(toConstantVal ci)`;`ps:kexpr list`;`raw:kexpr`;`ty:kexpr`;
    `d:num`;`ks:kname list`;`us:klevel list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`rho:num->V`]SOURCE_INST_PIS_LEVEL_GRADING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`args:kexpr list`;`cv_type(toConstantVal ci)`;`ps:kexpr list`;`raw:kexpr`;`ty:kexpr`;
    `d:num`;`ks:kname list`;`us:klevel list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`rho:num->V`;`rho:num->V`]SOURCE_INST_PIS_LEVEL_READING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[SOURCE_GRADEDTY] THEN
  ASM_MESON_TAC[SOURCE_GRADEDTY]);;
let source_named_instance_type_theorems=[
 "SOURCE_NAMED_INSTANCE_TYPED",SOURCE_NAMED_INSTANCE_TYPED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NAMED INSTANCE TYPE VERIFIED] %s\n%!" name)source_named_instance_type_theorems;;
