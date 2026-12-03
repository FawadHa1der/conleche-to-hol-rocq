(* The actual typed normalized leaf discharges the comparison-side
   parameter fit. The executed class check then fixes its exact class
   parameter vector and universe valuation, including proof points. *)
open Con_leche;;
open Source_restored_call_parameters;;
open Source_restored_named_class_readings;;
open Source_named_leaf_full_fit;;
let SOURCE_TYPED_NAMED_CLASS_READINGS = prove
 (`!S cval env phi r rho p pfvs cvs us xs ls ys D m n cv caps base f d reference leaf leafName leafLevels indices.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\ source_boundVariables pfvs /\
   GSat S cval env(source_variableContext pfvs)phi rho /\ source_memberNames p=MAP cv_name cvs /\
   ALL(\cv. cv_lparams cv=source_blockLps p /\ source_closedWithParams(source_blockLps p)(cv_type cv) /\
     ?caps. Env_find env(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   source_targetClassMatch r env p(MAP cv_type cvs)pfvs us xs ls ys=INR T /\
   source_lfpFormerEntry D env m n cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    base(source_lfpOwnParams D m)(MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list))a)phi rho)xs) /\
   source_lfpFormerRecord S D env cval /\ source_nthOption(source_lfpNames D)m=SOME n /\
   LENGTH leafLevels=LENGTH(cv_lparams cv) /\ LENGTH ys=LENGTH(source_lfpParams D) /\
   LENGTH(getAppArgs leaf)=LENGTH ys+LENGTH(source_lfpIndices D m) /\
   source_framedTypeAt S cval env phi reference d leaf /\
   source_partialImages S cval env phi f d(LENGTH(pfvs:kexpr list))reference rho /\
   source_fvarRange leaf<=d /\ source_bvarBound leaf=0 /\ getAppFn leaf=EConst leafName leafLevels /\
   source_eraseFVarTys(source_replaceFVars f leaf)=mkAppN(EConst n ls)
    (APPEND(MAP source_eraseFVarTys ys)(MAP source_eraseFVarTys indices)) ==>
   leafName=n /\
   Level_substFn phi(source_lfpLparams D)us=Level_substFn phi(source_lfpLparams D)leafLevels /\
   MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list))a)phi rho)xs=
    MAP(\a. interp S cval env(source_readAt d a)phi reference)(source_take(LENGTH ys)(getAppArgs leaf))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`f:num->kexpr option`;
   `d:num`;`LENGTH(pfvs:kexpr list)`;`reference:num->V`;`rho:num->V`;`leaf:kexpr`;`leafName:kname`;
   `leafLevels:klevel list`;`n:kname`;`ls:klevel list`;`ys:kexpr list`;`indices:kexpr list`]
   SOURCE_RESTORED_NAMED_CALL_PARAMETERS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
   `m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`phi:kname->num`;`reference:num->V`;
   `leafLevels:klevel list`;`leaf:kexpr`;`LENGTH(ys:kexpr list)`;`d:num`;`base:num->V`]SOURCE_NAMED_LEAF_FULL_FIT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_MESON_TAC[GEM_LEGACY];
      REWRITE_TAC[GSYM(ASSUME `(leafName:kname)=n`)] THEN FIRST_ASSUM ACCEPT_TAC];STRIP_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
   `rho:num->V`;`p:source_block_shape`;`pfvs:kexpr list`;`cvs:constant_val list`;`us:klevel list`;`xs:kexpr list`;
   `ls:klevel list`;`ys:kexpr list`;`D:source_lfp_datum`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
   `base:num->V`;`f:num->kexpr option`;`d:num`;`reference:num->V`;`leaf:kexpr`;`leafName:kname`;
   `leafLevels:klevel list`;`indices:kexpr list`]SOURCE_RESTORED_NAMED_CLASS_READINGS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_typed_named_class_readings_theorems=["SOURCE_TYPED_NAMED_CLASS_READINGS",SOURCE_TYPED_NAMED_CLASS_READINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TYPED NAMED CLASS READINGS VERIFIED] %s\n%!" name)source_typed_named_class_readings_theorems;;
