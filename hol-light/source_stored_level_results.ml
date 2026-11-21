(* The persistent canonical return row keeps its exact value after the
   actual universe instance and conservative environment extension. *)
open Con_leche;;
open Source_stored_level_fields;;
open Source_stored_ctor_results;;
open Source_ctor_result_levels;;
open Source_retained_ctor_readings;;
let SOURCE_LFP_CTOR_LEVEL_RESULT_VALUES = prove
 (`!D m j cv nf us canon fs body S cval env phi rho.
   source_lfpCtorResult D m j cv nf /\ source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\
   source_lfpCtorCanonicalSupport D cv /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH(source_lfpLparams D)=LENGTH(cv_lparams cv) /\
   LENGTH us=LENGTH(source_lfpLparams D) /\
   source_nestCanonCrest(source_lfpNames D)(MAP LParam(source_lfpLparams D))(LENGTH(source_lfpParams D))
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))=SOME canon /\
   source_stripPis nf canon=SOME(fs,body) ==>
   MAP(\a. interp S cval env a phi rho)
    (source_readCtorResults(LENGTH(source_lfpParams D)+source_lfpMembers D)nf
      (source_instantiateLevels(source_lfpLparams D)us canon))=
   MAP(\a. interp S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)a
      (Level_substFn phi(source_lfpLparams D)us)rho)(source_getDefault(source_lfpResults D m)j[])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_exprParams(source_lfpLparams D)canon` ASSUME_TAC THENL
   [MP_TAC(SPECL[`D:source_lfp_datum`;`cv:constant_val`;`us:klevel list`;`canon:kexpr`]SOURCE_LFP_CTOR_LEVEL_CANON) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`canon:kexpr`;`nf:num`;`fs:kexpr list`;`body:kexpr`;`source_lfpLparams D`;`us:klevel list`;
    `LENGTH(source_lfpParams D)+source_lfpMembers D`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`rho:num->V`]SOURCE_CTOR_RESULT_VALUES_LEVELS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `source_getDefault(source_lfpResults D m)j[]=
    source_readCtorResults(LENGTH(source_lfpParams D)+source_lfpMembers D)nf canon` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CTOR_RESULT_CANONICAL THEN EXISTS_TAC `cv:constant_val` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_RETAINED_CTOR_INDEX_VALUES THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_CTOR_CANONICAL_SUPPORT]);;
let source_stored_level_results_theorems=["SOURCE_LFP_CTOR_LEVEL_RESULT_VALUES",SOURCE_LFP_CTOR_LEVEL_RESULT_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED LEVEL RESULTS VERIFIED] %s\n%!" name)source_stored_level_results_theorems;;
