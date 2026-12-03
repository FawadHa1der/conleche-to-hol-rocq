(* Nonpoint constructor applications recover their actual argument fits
   from graded slots, complementing the explicit certificates in case3. *)
open Con_leche;;
open Source_stored_literal_telescope;;
open Source_literal_ctor_computation;;
open Source_named_parameter_fit;;
open Source_rule_split;;
let SOURCE_NONPOINT_STORED_CTOR_COMPUTATION = prove
 (`!S D m j cv nf us cval env phi fs d rho margs values xs.
   SetTheory S /\ EnvModel_pred S env cval /\
   source_lfpFormerRecord S D env cval /\ source_lfpCtorValues S D cval env /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\
   source_lfpCtorCanonicalSupport D cv /\ source_lfpCtorParamLaw S D cv cval env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH us=LENGTH(source_lfpLparams D) /\
   m<source_lfpMembers D /\ source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
   Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
   LENGTH margs=LENGTH(source_lfpParams D)+nf /\
   GradedDenoted S cval env(source_readAt d(mkAppN(EConst(cv_name cv)us)margs))phi rho /\
   ~(interp S cval env(source_readAt d(mkAppN(EConst(cv_name cv)us)margs))phi rho=st_pt S) /\
   values=MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take(LENGTH(source_lfpParams D))margs) /\
   xs=MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_drop(LENGTH(source_lfpParams D))margs) ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    (\i. st_empty S)(source_lfpParams D)values /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    (source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))
      (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))))fs xs /\
   spine_apps S(interp S cval env(EConst(cv_name cv)us)phi rho)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)margs)=
    source_lfpInjection D(Level_substFn phi(source_lfpLparams D)us)m j xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `cv_lparams cv=source_lfpLparams D` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CTOR_PARAM_LAW];ALL_TAC] THEN
  SUBGOAL_THEN `?ps rawfs body. cv_type cv=source_mkPis(APPEND ps rawfs)body /\
    LENGTH ps=LENGTH(source_lfpParams D) /\ LENGTH rawfs=nf`
   (X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `rawfs:kexpr list`
     (X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC))) THENL
   [MATCH_MP_TAC SOURCE_LFP_CTOR_LITERAL_TELESCOPE THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`m:num`;`j:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(values:V list)=LENGTH(ps:kexpr list) /\
   MAP(\a. interp S cval env(source_readAt d a)phi rho)margs=APPEND values xs` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL[`margs:kexpr list`;`LENGTH(source_lfpParams D)`;`nf:num`]SOURCE_RULE_SPLIT_COUNTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_MAP;GSYM MAP_APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env(Level_substFn phi(source_lfpLparams D)us)
    (\i. st_empty S)(APPEND ps rawfs)(APPEND values xs)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
      `cv_name cv`;`us:klevel list`;`CICtor cv(LENGTH(source_lfpParams D))nf`;
      `APPEND(ps:kexpr list)rawfs`;`body:kexpr`;`MAP(source_readAt d)(margs:kexpr list)`;
      `[]:kexpr list`;`\i:num. st_empty S`]SOURCE_NAMED_PARAMETER_FIT) THEN
    REWRITE_TAC[toConstantVal;APPEND_NIL;LENGTH_MAP;LENGTH_APPEND;GSYM MAP_o;o_DEF] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `GradedDenoted S cval env(source_readAt d(mkAppN(EConst(cv_name cv)us)margs))phi rho` THEN
      UNDISCH_TAC `~(interp S cval env(source_readAt d(mkAppN(EConst(cv_name cv)us)margs))phi rho=st_pt S)` THEN
      REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN] THEN MESON_TAC[];
      ASM_REWRITE_TAC[]];ALL_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_LFP_LITERAL_CTOR_FITS)))SOURCE_LFP_LITERAL_CTOR_FITS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `spine_apps S(interp S cval env(EConst(cv_name cv)us)phi rho)(APPEND values xs)=
    source_lfpInjection D(Level_substFn phi(source_lfpLparams D)us)m j xs` ASSUME_TAC THENL
   [MP_TAC(SPECL(fst(strip_forall(concl SOURCE_LFP_LITERAL_CTOR_VALUE)))SOURCE_LFP_LITERAL_CTOR_VALUE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(MP_TAC o SPEC `rho:num->V`)] THEN
    REWRITE_TAC[];ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
   [ASSUME `MAP(\a. interp S cval env(source_readAt d a)phi rho)margs=APPEND values xs`] THEN
  FIRST_ASSUM ACCEPT_TAC);;
let source_nonpoint_stored_computation_theorems=["SOURCE_NONPOINT_STORED_CTOR_COMPUTATION",SOURCE_NONPOINT_STORED_CTOR_COMPUTATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NONPOINT STORED COMPUTATION VERIFIED] %s\n%!" name)source_nonpoint_stored_computation_theorems;;
