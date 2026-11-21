(* At a positive packed index, the actual accepted source field checks
   recover a stored erased payload. Both field and result correspondence
   are derived from the persistent raw-constructor readings. *)
open Con_leche;;
open Source_sum_ctor_payload_unique;;
open Source_stored_opened_results;;
open Source_stored_ctor_field_length;;
open Source_positive_index_packing;;
let SOURCE_LFP_CHECKED_PAYLOAD_UNIQUE = prove
 (`!S D m j cv nf cval env phi values r support t ni prop cvTa checked idx xs ys.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_lfpFormerRecord S D env cval /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\
   source_lfpCtorCanonicalSupport D cv /\ source_lfpCtorResult D m j cv nf /\ source_lfpCtorReturnGuard D m cv nf /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ cv_lparams cv=source_lfpLparams D /\
   Level_substFn phi(source_lfpLparams D)(MAP LParam(source_lfpLparams D))=phi /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
    (\i. st_empty S)(source_lfpParams D)values /\
   source_spineFit S cval env phi(\i. st_empty S)(source_formerParameters(LENGTH(source_lfpParams D))cv)values /\
   source_checkSumCtor r support env t(source_lfpLparams D)(LENGTH(source_lfpParams D))ni
    (source_lfpSort D)prop T cv nf cvTa=INR checked /\ Level_eval phi(source_lfpSort D)=0 /\
   ~(source_lfpIndexLevel D phi m=0) /\
   source_lfpFit S D phi(source_consValues values(\i. st_empty S))
    (source_lfpCarrier S D phi(source_consValues values(\i. st_empty S)))m idx j xs /\
   source_lfpFit S D phi(source_consValues values(\i. st_empty S))
    (source_lfpCarrier S D phi(source_consValues values(\i. st_empty S)))m idx j ys ==>
   xs=ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`support:kenv`;`env:kenv`;`t:kname`;`source_lfpLparams D`;
    `LENGTH(source_lfpParams D)`;`ni:num`;`source_lfpSort D`;`prop:bool`;`T`;`cv:constant_val`;`nf:num`;
    `cvTa:constant_val`;`checked:constant_val#klevel list`]SOURCE_SUM_CTOR_RETURN_CHECKED) THEN
  ASM_REWRITE_TAC[SOURCE_CTOR_RETURN_CHECKED] THEN
  DISCH_THEN(X_CHOOSE_THEN `raw:kexpr list#kexpr`(X_CHOOSE_THEN `pvs:kexpr list`(X_CHOOSE_THEN `tail:kexpr`
    (X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC))))) THEN
  UNDISCH_TAC `source_lfpFit S D phi(source_consValues values(\i. st_empty S))
    (source_lfpCarrier S D phi(source_consValues values(\i. st_empty S)))m idx j xs` THEN
  REWRITE_TAC[SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT;SOURCE_INDEX_VALUE] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `source_lfpFit S D phi(source_consValues values(\i. st_empty S))
    (source_lfpCarrier S D phi(source_consValues values(\i. st_empty S)))m idx j ys` THEN
  REWRITE_TAC[SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT;SOURCE_INDEX_VALUE] THEN
  DISCH_THEN(X_CHOOSE_THEN `gs:kexpr list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `gs:kexpr list=fs` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(fs:kexpr list)=nf` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CTOR_FIELDS_LENGTH THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`phi:kname->num`;
      `source_consValues values(\i. st_empty S)`;`source_lfpCarrier S D phi(source_consValues values(\i. st_empty S))`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_PARAMS_FITTED;SOURCE_LFP_CARRIER_TYPED];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(xs:V list)=nf /\ LENGTH(ys:V list)=nf` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `MAP(\a. interp S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)a phi
      (source_consValues xs(source_lfpFrame S D phi(source_consValues values(\i. st_empty S))
       (source_lfpCarrier S D phi(source_consValues values(\i. st_empty S))))))
     (source_getDefault(source_lfpResults D m)j[])=
    MAP(\a. interp S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)a phi
      (source_consValues ys(source_lfpFrame S D phi(source_consValues values(\i. st_empty S))
       (source_lfpCarrier S D phi(source_consValues values(\i. st_empty S))))))
     (source_getDefault(source_lfpResults D m)j[])` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POSITIVE_INDEX_INJECTIVE THEN MAP_EVERY EXISTS_TAC[`S:st_ops`;`source_lfpIndexLevel D phi m`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`values:V list`;`pvs:kexpr list`;`tail:kexpr`;`fs:kexpr list`;`xs:V list`]
    SOURCE_LFP_STORED_OPENED_FIELD_FIT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`values:V list`;`pvs:kexpr list`;`tail:kexpr`;`fs:kexpr list`;`ys:V list`]
    SOURCE_LFP_STORED_OPENED_FIELD_FIT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`values:V list`;`pvs:kexpr list`;`tail:kexpr`;`xs:V list`]
    SOURCE_LFP_STORED_OPENED_RESULTS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`values:V list`;`pvs:kexpr list`;`tail:kexpr`;`ys:V list`]
    SOURCE_LFP_STORED_OPENED_RESULTS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_SUM_CTOR_PAYLOAD_UNIQUE THEN
  MAP_EVERY EXISTS_TAC[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `support:kenv`;`t:kname`;`source_lfpLparams D`;`LENGTH(source_lfpParams D)`;`ni:num`;`source_lfpSort D`;`prop:bool`;
    `cv:constant_val`;`nf:num`;`cvTa:constant_val`;`checked:constant_val#klevel list`;`pvs:kexpr list`;`tail:kexpr`;
    `fvs:kexpr list`;`body:kexpr`;`\i:num. st_empty S`;`values:V list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_stored_checked_payload_unique_theorems=["SOURCE_LFP_CHECKED_PAYLOAD_UNIQUE",SOURCE_LFP_CHECKED_PAYLOAD_UNIQUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CHECKED PAYLOAD UNIQUE VERIFIED] %s\n%!" name)source_stored_checked_payload_unique_theorems;;
