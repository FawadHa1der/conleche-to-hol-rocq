(* Grading of the exact instantiated remainder follows the same source
   substitution as its reading; checked parameter grades are preserved. *)
open Con_leche;;
open Source_instance_type_reading;;
open Source_parameter_result_grading;;
open Source_result_parameter_syntax;;
open Source_raw_result_values;;
open Source_universe_telescope;;
let SOURCE_INST_PIS_RAW_GRADING = prove
 (`!args cty ps raw ty d S cval env phi rho.
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_stripPis(LENGTH args)cty=SOME(ps,raw) /\ source_instPisWith args cty=SOME ty /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
   ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)args ==>
   (GradedDenoted S cval env(source_readAt d ty)phi rho <=>
    GradedDenoted S cval env raw phi
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_mkPis ps raw=cty /\ LENGTH(ps:kexpr list)=LENGTH(args:kexpr list)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STRIP_PIS_REBUILD];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange raw=0 /\ source_bvarBound raw<=LENGTH(args:kexpr list)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`ps:kexpr list`;`raw:kexpr`;`0`;`0`]SOURCE_MK_PIS_RESULT_BOUNDS) THEN
    ASM_REWRITE_TAC[LE_0;ADD_CLAUSES;LE];ALL_TAC] THEN
  SUBGOAL_THEN `source_specializeFields args []=[]` ASSUME_TAC THENL
   [MP_TAC(SPECL[`args:kexpr list`;`[]:kexpr list`]SOURCE_SPECIALIZE_FIELDS_LENGTH) THEN REWRITE_TAC[LENGTH;LENGTH_EQ_NIL];ALL_TAC] THEN
  SUBGOAL_THEN `ty=source_specializeResult args 0 raw` ASSUME_TAC THENL
   [MP_TAC(SPECL[`args:kexpr list`;`ps:kexpr list`;`[]:kexpr list`;`raw:kexpr`;`ty:kexpr`]
      SOURCE_SPECIALIZED_TELESCOPE_SYNTAX) THEN ASM_REWRITE_TAC[SOURCE_MK_PIS;LENGTH;SOURCE_SPECIALIZE_FIELDS];ALL_TAC] THEN
  MP_TAC(SPECL[`args:kexpr list`;`raw:kexpr`;`d:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`rho:num->V`;`[]:V list`]SOURCE_SPECIALIZED_RESULT_GRADING) THEN
  ASM_SIMP_TAC[LENGTH;SOURCE_CONS_VALUES;ADD_CLAUSES;LE_0;GSYM SOURCE_READ_AT;SOURCE_CLOSE_NO_FVARS]);;
let SOURCE_INST_PIS_LEVEL_GRADING = prove
 (`!args cty ps raw ty d ks us S cval env phi rho.
   source_closedWithParams ks cty /\ cty=source_mkPis ps raw /\ LENGTH ps=LENGTH args /\ LENGTH ks=LENGTH us /\
   source_instPisWith args(source_instantiateLevels ks us cty)=SOME ty /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
   ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)args ==>
   (GradedDenoted S cval env(source_readAt d ty)phi rho <=>
    GradedDenoted S cval env raw(Level_substFn phi ks us)
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange(source_instantiateLevels ks us cty)=0 /\
   source_bvarBound(source_instantiateLevels ks us cty)=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INSTANTIATE_CLOSED THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`args:kexpr list`;`source_instantiateLevels ks us cty`;`MAP(source_instantiateLevels ks us)ps`;
    `source_instantiateLevels ks us raw`;`ty:kexpr`;`d:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_INST_PIS_RAW_GRADING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_LEVELS_MK_PIS] THEN
    SUBGOAL_THEN `LENGTH(args:kexpr list)=LENGTH(MAP(source_instantiateLevels ks us)ps)` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[LENGTH_MAP];REWRITE_TAC[SOURCE_STRIP_MK_PIS]];ALL_TAC] THEN
  SUBGOAL_THEN `source_exprParams ks raw` ASSUME_TAC THENL
   [UNDISCH_TAC `source_closedWithParams ks cty` THEN ASM_REWRITE_TAC[SOURCE_CLOSED_WITH_PARAMS;SOURCE_MK_PIS_PARAMS] THEN MESON_TAC[];
    ASM_SIMP_TAC[SOURCE_GRADED_LEVELS]]);;
let source_instance_type_grading_theorems=[
 "SOURCE_INST_PIS_RAW_GRADING",SOURCE_INST_PIS_RAW_GRADING;
 "SOURCE_INST_PIS_LEVEL_GRADING",SOURCE_INST_PIS_LEVEL_GRADING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INSTANCE TYPE GRADING VERIFIED] %s\n%!" name)source_instance_type_grading_theorems;;
