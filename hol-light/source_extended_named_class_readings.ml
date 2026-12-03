(* The selected named leaf is restored below generated field/argument
   binders, while the actual class comparison uses the earlier opener
   frame. Scope/drop transport connects these two actual valuations. *)
open Con_leche;;
open Source_target_class_extended_readings;;
open Source_restored_call_parameters;;
open Source_named_leaf_full_fit;;
let SOURCE_EXTENDED_NAMED_CLASS_READINGS = prove
 (`!S cval env phi r rho p pfvs cvs us xs ls ys D m n cv caps base f d reference leaf leafName leafLevels indices extra.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\ source_boundVariables pfvs /\
   GSat S cval env(source_variableContext pfvs)phi(source_dropFrame extra rho) /\ source_memberNames p=MAP cv_name cvs /\
   ALL(\cv. cv_lparams cv=source_blockLps p /\ source_closedWithParams(source_blockLps p)(cv_type cv) /\
     ?caps. Env_find env(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   source_targetClassMatch r env p(MAP cv_type cvs)pfvs us xs ls ys=INR T /\
   source_lfpFormerEntry D env m n cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   ALL(source_frame(LENGTH pfvs))xs /\ ALL(source_frame(LENGTH pfvs))ys /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    base(source_lfpOwnParams D m)(MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi rho)xs) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)leafLevels)
    base(source_lfpOwnParams D m)
     (MAP(\a. interp S cval env(source_readAt d a)phi reference)(source_take(LENGTH ys)(getAppArgs leaf))) /\
   source_partialImages S cval env phi f d(LENGTH(pfvs:kexpr list)+extra)reference rho /\
   source_fvarRange leaf<=d /\ source_bvarBound leaf=0 /\ getAppFn leaf=EConst leafName leafLevels /\
   source_eraseFVarTys(source_replaceFVars f leaf)=mkAppN(EConst n ls)
    (APPEND(MAP source_eraseFVarTys ys)(MAP source_eraseFVarTys indices)) ==>
   leafName=n /\
   Level_substFn phi(source_lfpLparams D)us=Level_substFn phi(source_lfpLparams D)leafLevels /\
   MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi rho)xs=
    MAP(\a. interp S cval env(source_readAt d a)phi reference)(source_take(LENGTH ys)(getAppArgs leaf))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`f:num->kexpr option`;
   `d:num`;`LENGTH(pfvs:kexpr list)+extra`;`reference:num->V`;`rho:num->V`;`leaf:kexpr`;`leafName:kname`;
   `leafLevels:klevel list`;`n:kname`;`ls:klevel list`;`ys:kexpr list`;`indices:kexpr list`]
   SOURCE_RESTORED_NAMED_CALL_PARAMETERS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
    (Level_substFn phi(source_lfpLparams D)ls)base(source_lfpOwnParams D m)
    (MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi rho)ys)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `(leafLevels:klevel list)=ls`);
     ASSUME `MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi rho)ys=
      MAP(\a. interp S cval env(source_readAt d a)phi reference)(source_take(LENGTH ys)(getAppArgs leaf))`] THEN
    FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
   `rho:num->V`;`p:source_block_shape`;`pfvs:kexpr list`;`cvs:constant_val list`;`us:klevel list`;`xs:kexpr list`;
   `ls:klevel list`;`ys:kexpr list`;`D:source_lfp_datum`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
   `base:num->V`;`extra:num`]SOURCE_TARGET_CLASS_EXTENDED_READINGS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[ASSUME `(leafLevels:klevel list)=ls`] THEN FIRST_ASSUM ACCEPT_TAC;
   TRANS_TAC EQ_TRANS `MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi rho)ys` THEN
   CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let SOURCE_TYPED_EXTENDED_NAMED_CLASS_READINGS = prove
 (`!S cval env phi r rho p pfvs cvs us xs ls ys D m n cv caps base f d reference leaf leafName leafLevels indices extra.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\ source_boundVariables pfvs /\
   GSat S cval env(source_variableContext pfvs)phi(source_dropFrame extra rho) /\ source_memberNames p=MAP cv_name cvs /\
   ALL(\cv. cv_lparams cv=source_blockLps p /\ source_closedWithParams(source_blockLps p)(cv_type cv) /\
     ?caps. Env_find env(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   source_targetClassMatch r env p(MAP cv_type cvs)pfvs us xs ls ys=INR T /\
   source_lfpFormerEntry D env m n cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   ALL(source_frame(LENGTH pfvs))xs /\ ALL(source_frame(LENGTH pfvs))ys /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    base(source_lfpOwnParams D m)(MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi rho)xs) /\
   source_lfpFormerRecord S D env cval /\ source_nthOption(source_lfpNames D)m=SOME n /\
   LENGTH leafLevels=LENGTH(cv_lparams cv) /\ LENGTH ys=LENGTH(source_lfpParams D) /\
   LENGTH(getAppArgs leaf)=LENGTH ys+LENGTH(source_lfpIndices D m) /\
   source_framedTypeAt S cval env phi reference d leaf /\
   source_partialImages S cval env phi f d(LENGTH(pfvs:kexpr list)+extra)reference rho /\
   source_fvarRange leaf<=d /\ source_bvarBound leaf=0 /\ getAppFn leaf=EConst leafName leafLevels /\
   source_eraseFVarTys(source_replaceFVars f leaf)=mkAppN(EConst n ls)
    (APPEND(MAP source_eraseFVarTys ys)(MAP source_eraseFVarTys indices)) ==>
   leafName=n /\
   Level_substFn phi(source_lfpLparams D)us=Level_substFn phi(source_lfpLparams D)leafLevels /\
   MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi rho)xs=
    MAP(\a. interp S cval env(source_readAt d a)phi reference)(source_take(LENGTH ys)(getAppArgs leaf))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`f:num->kexpr option`;
   `d:num`;`LENGTH(pfvs:kexpr list)+extra`;`reference:num->V`;`rho:num->V`;`leaf:kexpr`;`leafName:kname`;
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
   `leafLevels:klevel list`;`indices:kexpr list`;`extra:num`]SOURCE_EXTENDED_NAMED_CLASS_READINGS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_extended_named_class_readings_theorems=[
 "SOURCE_EXTENDED_NAMED_CLASS_READINGS",SOURCE_EXTENDED_NAMED_CLASS_READINGS;
 "SOURCE_TYPED_EXTENDED_NAMED_CLASS_READINGS",SOURCE_TYPED_EXTENDED_NAMED_CLASS_READINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE EXTENDED NAMED CLASS READINGS VERIFIED] %s\n%!" name)source_extended_named_class_readings_theorems;;
