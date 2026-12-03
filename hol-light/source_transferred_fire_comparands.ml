(* Actual runtime comparands in the installed environment agree with the
   generated parameters fitted in the previous constructor model. *)
open Con_leche;;
open Source_checked_fire_comparands;;
open Source_transferred_parameter_values;;
let SOURCE_TRANSFERRED_NESTED_COMPARANDS = prove
 (`!S cval env next out phi rho d Gamma name cv mI rp rules rl us ctorLps args cr cenv g k rc incoming c m rhss find
     slot fvs major ty base prefix indices.
   GradedTransfer S cval env next out /\
   source_classRecTyOk cr cenv g k rc incoming c=INR cv /\ source_generationReady g /\
   m=source_getDefault(source_genClasses g)c source_defaultMajor /\ rp=LENGTH(source_genPrefix g) /\
   source_majorMember m=NONE /\ MEM rl(source_tgtStoredRules find cv rp m rhss) /\
   source_rulesScoped out /\ Env_find out name=SOME(CIRec cv mI rp rules) /\ MEM rl rules /\
   LENGTH args=mI+1 /\ rp<=LENGTH args /\ LENGTH us=LENGTH(cv_lparams cv) /\ LENGTH Gamma=d /\
   ALL(source_compareReady S next out phi d Gamma rho)args /\
   prefix=MAP(\a. interp S next out(source_readAt d a)phi rho)(rule_take rp args) /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME slot /\
   source_genMajor g c rp=SOME(fvs,major) /\ source_classGenRecTy g c=SOME ty /\
   GradedDenoted S cval env(source_readAt 0 ty)(Level_substFn phi(cv_lparams cv)us)base /\
   source_spineFit S cval env(Level_substFn phi(cv_lparams cv)us)base(source_readFields 0(source_genPrefix g))prefix /\
   source_spineFit S cval env(Level_substFn phi(cv_lparams cv)us)(source_consValues prefix base)
    (source_readFields rp(MAP source_fvarTypeD fvs))indices ==>
   ALL(source_compareReady S next out phi d Gamma rho)(SND(source_recFireComparands rl(cv_lparams cv)us ctorLps args rp)) /\
   MAP(\a. interp S next out(source_readAt d a)phi rho)(SND(source_recFireComparands rl(cv_lparams cv)us ctorLps args rp))=
    MAP(\e. interp S cval env(source_readAt rp e)(Level_substFn phi(cv_lparams cv)us)(source_consValues prefix base))(source_majorArgs m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\e. GradedDenoted S next out(source_readAt rp e)(Level_substFn phi(cv_lparams cv)us)(source_consValues prefix rho) /\
    interp S next out(source_readAt rp e)(Level_substFn phi(cv_lparams cv)us)(source_consValues prefix rho)=
    interp S cval env(source_readAt rp e)(Level_substFn phi(cv_lparams cv)us)(source_consValues prefix base))(source_majorArgs m)`
    ASSUME_TAC THENL
   [MP_TAC(SPECL(List.map(vsubst[`Level_substFn phi(cv_lparams cv)us`,`phi:kname->num`])
      (fst(strip_forall(concl SOURCE_FITTED_PARAMETERS_TRANSFER))))SOURCE_FITTED_PARAMETERS_TRANSFER) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];ASM_REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\e. GradedDenoted S next out(source_readAt rp e)(Level_substFn phi(cv_lparams cv)us)
    (source_consValues(MAP(\a. interp S next out(source_readAt d a)phi rho)(rule_take rp args))rho))(source_majorArgs m)`
    ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(ASSUME `prefix=MAP(\a. interp S next out(source_readAt d a)phi rho)(rule_take rp args)`)] THEN
    ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`next:kname->(kname->num)->V`,`cval:kname->(kname->num)->V`;`out:kenv`,`env:kenv`])
    (fst(strip_forall(concl SOURCE_CHECKED_NESTED_COMPARANDS))))SOURCE_CHECKED_NESTED_COMPARANDS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `MAP(\e. interp S next out(source_readAt rp e)(Level_substFn phi(cv_lparams cv)us)
    (source_consValues prefix rho))(source_majorArgs m)` THEN CONJ_TAC THENL
   [REWRITE_TAC[ASSUME `prefix=MAP(\a. interp S next out(source_readAt d a)phi rho)(rule_take rp args)`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[ALL_MEM]]);;
let source_transferred_fire_comparands_theorems=["SOURCE_TRANSFERRED_NESTED_COMPARANDS",SOURCE_TRANSFERRED_NESTED_COMPARANDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TRANSFERRED FIRE COMPARANDS VERIFIED] %s\n%!" name)source_transferred_fire_comparands_theorems;;
