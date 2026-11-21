(* Persistent constructor computation reads the actual installed constant
   and applies it to the same frozen fitting payload, without a slot or
   nonpoint premise. *)
open Con_leche;;
open Source_stored_ctor_values;;
let SOURCE_LFP_CTOR_VALUE_APPLICATION = prove
 (`!S D cval env m j cv np nf phi us rho values xs fs.
   source_lfpCtorValues S D cval env /\ m<source_lfpMembers D /\
   source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
   Env_find env(cv_name cv)=SOME(CICtor cv np nf) /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(cv_lparams cv)us)
    (\i. st_empty S)(source_lfpParams D)values /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(cv_lparams cv)us)
    (source_lfpFrame S D(Level_substFn phi(cv_lparams cv)us)(source_consValues values(\i. st_empty S))
      (source_lfpCarrier S D(Level_substFn phi(cv_lparams cv)us)(source_consValues values(\i. st_empty S))))fs xs ==>
   spine_apps S(interp S cval env(EConst(cv_name cv)us)phi rho)(APPEND values xs)=
    source_lfpInjection D(Level_substFn phi(cv_lparams cv)us)m j xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cval:kname->(kname->num)->V`;`env:kenv`;`m:num`;`j:num`;
    `fs:kexpr list`;`cv_name cv`;`cv:constant_val`;`np:num`;`nf:num`]SOURCE_LFP_CTOR_VALUES_LOOKUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `cv_name cv`;`us:klevel list`;`CICtor cv np nf`]INTERP_ECONST_SOME) THEN
  ASM_REWRITE_TAC[toConstantVal] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `source_lfpCtorValue S D m j cv(cval(cv_name cv))` THEN
  REWRITE_TAC[SOURCE_LFP_CTOR_VALUE;LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(MP_TAC o SPECL[`phi:kname->num`;`us:klevel list`;`values:V list`;`xs:V list`;`fs:kexpr list`]) THEN
  ASM_REWRITE_TAC[]);;
let source_stored_ctor_value_application_theorems=["SOURCE_LFP_CTOR_VALUE_APPLICATION",SOURCE_LFP_CTOR_VALUE_APPLICATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CTOR VALUE APPLICATION VERIFIED] %s\n%!" name)source_stored_ctor_value_application_theorems;;
