(* The actual prepared nonpoint constructor supplies the decoder's exact
   rule position and fields. No case-3 certificate or comparison premise
   is used; the original major supplies caller carrier membership. *)
open Con_leche;;
open Spine_model;;
open Source_syntax;;
open Source_nat_reduction;;
open Source_comparison_values;;
open Source_prepared_nonpoint_ready;;
open Source_nonpoint_injection_decoder;;
open Source_nonpoint_stored_computation;;
open Source_stored_ctor_parameters;;
open Source_stored_lfp_state;;
open Source_class_union;;
let SOURCE_PREPARED_NONPOINT_STORED_DECODER = prove
 (`!S D m j cv nf us cval env phi fs d rho margs values xs count data levels params member tag idx Gamma major prepared.
   SetTheory S /\ EnvModel_pred S env cval /\
   source_lfpFormerRecord S D env cval /\ source_lfpCtorValues S D cval env /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\
   source_lfpCtorCanonicalSupport D cv /\ source_lfpCtorParamLaw S D cv cval env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\
   m<source_lfpMembers D /\ source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
   Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
   LENGTH margs=LENGTH(source_lfpParams D)+nf /\ margs=getAppArgs prepared /\
   getAppFn prepared=EConst(cv_name cv)us /\
   values=MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take(LENGTH(source_lfpParams D))margs) /\
   xs=MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_drop(LENGTH(source_lfpParams D))margs) /\
   GSat S cval env Gamma phi rho /\ source_compareReady S cval env phi d Gamma rho major /\
   ~(interp S cval env(source_readAt d major)phi rho=st_pt S) /\
   source_redClaim S cval env phi d major prepared /\
   tag<count /\ data tag=D /\ member tag=m /\
   source_lfpParamSat S D(levels tag)(params tag) /\ source_lfpInjectionLaw S D /\
   st_mem S idx(source_classIndexSpace S data levels params member tag) /\
   st_mem S(interp S cval env(source_readAt d major)phi rho)
    (st_app S(source_classCarrier S data levels params member tag)idx) ==>
   source_classDecoded S count data levels params member
    (c_unionTagged(st_core S)tag idx(interp S cval env(source_readAt d major)phi rho))(tag,(j,xs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpCore S D /\ m<source_lfpWidth D` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_PREPARED_NONPOINT_READY)))SOURCE_PREPARED_NONPOINT_READY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `GradedDenoted S cval env(source_readAt d prepared)phi rho` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_COMPARE_READY];ALL_TAC] THEN
  SUBGOAL_THEN `cv_lparams cv=source_lfpLparams D` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CTOR_PARAM_LAW];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(us:klevel list)=LENGTH(source_lfpLparams D)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
     `d:num`;`prepared:kexpr`;`cv_name cv`;`us:klevel list`;`CICtor cv(LENGTH(source_lfpParams D))nf`]
      SOURCE_GRADED_NAMED_HEAD_ARITY) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[toConstantVal]];ALL_TAC] THEN
  SUBGOAL_THEN `mkAppN(EConst(cv_name cv)us)margs=prepared` ASSUME_TAC THENL
   [ASM_MESON_TAC[MKAPPN_GETAPP];ALL_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_NONPOINT_STORED_CTOR_COMPUTATION)))SOURCE_NONPOINT_STORED_CTOR_COMPUTATION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_REWRITE_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `interp S cval env(source_readAt d major)phi rho=
    source_lfpInjection D(Level_substFn phi(source_lfpLparams D)us)m j xs` ASSUME_TAC THENL
   [(let prepared_eq=ASSUME `interp S cval env(source_readAt d prepared)phi rho=interp S cval env(source_readAt d major)phi rho` in
     let raw_eq=AP_TERM `\e:kexpr. interp S cval env(source_readAt d e)phi rho`
       (ASSUME `mkAppN(EConst(cv_name cv)us)margs=prepared`) in
     let const_read=REWRITE_CONV[SOURCE_READ_AT;SOURCE_CLOSEN]`source_readAt d(EConst(cv_name cv)us)` in
     let reading=REWRITE_RULE[BETA_THM;SOURCE_READ_MKAPPN;const_read;
       SPINE_INTERP_APPS;GSYM MAP_o;o_DEF]raw_eq in
     let computation=ASSUME `spine_apps S(interp S cval env(EConst(cv_name cv)us)phi rho)
       (MAP(\a. interp S cval env(source_readAt d a)phi rho)margs)=
       source_lfpInjection D(Level_substFn phi(source_lfpLparams D)us)m j xs` in
     ACCEPT_TAC(TRANS(SYM prepared_eq)(TRANS(SYM reading)computation)));ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`count:num`;`data:num->source_lfp_datum`;`levels:num->kname->num`;
    `params:num->num->V`;`member:num->num`;`tag:num`;`Level_substFn phi(source_lfpLparams D)us`;
    `idx:V`;`interp S cval env(source_readAt d major)phi rho`;`j:num`;`xs:V list`]
    SOURCE_NONPOINT_INJECTION_CLASS_DECODED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_REWRITE_TAC[];REWRITE_TAC[]]);;
let source_prepared_nonpoint_decoder_theorems=[
 "SOURCE_PREPARED_NONPOINT_STORED_DECODER",SOURCE_PREPARED_NONPOINT_STORED_DECODER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PREPARED NONPOINT DECODER VERIFIED] %s\n%!" name)source_prepared_nonpoint_decoder_theorems;;
