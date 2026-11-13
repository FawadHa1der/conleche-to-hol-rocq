(* Actual constructor insertion preserves stored arithmetic operations and
   their semantic recurrence certificates through the constructed model. *)
open Con_leche;;
open Source_ctor_model_fold;;
open Source_former_native_install;;
let SOURCE_CTORS_LOOKUP_GROWTH = prove
 (`!cs env np. source_formersFresh env(MAP FST cs) ==>
   source_lookupGrowth env(source_consSumCtors np cs env)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MAP;SOURCE_CONS_SUM_CTORS;SOURCE_LOOKUP_GROWTH];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `Env_find env(cv_name(FST(h:constant_val#num)))=NONE /\
    source_formersFresh(MK_env(CONS(CICtor(FST h)np(SND h))(env_consts env))(env_tables env))(MAP FST(t:(constant_val#num)list))`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CTORS_FRESH_STEP];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CONS_SUM_CTORS] THEN MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_TRANS THEN
  EXISTS_TAC `MK_env(CONS(CICtor(FST(h:constant_val#num))np(SND h))(env_consts env))(env_tables env)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_FRESH THEN ASM_REWRITE_TAC[ci_name;toConstantVal];ASM_MESON_TAC[]]);;
let SOURCE_CTORS_NATIVE_REFLECT = prove
 (`!cs env np c. source_natOpStored(source_consSumCtors np cs env)c ==> source_natOpStored env c`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_CONS_SUM_CTORS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CONS_SUM_CTORS] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_natOpStored(MK_env(CONS(CICtor(FST(h:constant_val#num))np(SND h))(env_consts env))(env_tables env))c`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`MK_env(CONS(CICtor(FST(h:constant_val#num))np(SND h))(env_consts env))(env_tables env)`;
      `np:num`;`c:kname`]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`env:kenv`;`CICtor(FST(h:constant_val#num))np(SND h)`;`c:kname`]SOURCE_NAT_STORED_NONDEF_REFLECT) THEN
  ASM_REWRITE_TAC[const_value]);;
let SOURCE_CTORS_NATIVE_CERTIFICATES = prove
 (`!cs S env cval w i np.
   SetTheory S /\ GradedEnvModel S env cval /\ source_formersFresh env(MAP FST cs) /\
   source_formersReady S env cval w i(MAP FST cs) /\
   source_natCertified S cval env /\ source_wfCertified S cval env ==>
   source_natCertified S(source_formerReadings(MAP FST cs)i w cval)(source_consSumCtors np cs env) /\
   source_wfCertified S(source_formerReadings(MAP FST cs)i w cval)(source_consSumCtors np cs env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedTransfer S cval env(source_formerReadings(MAP FST cs)i w cval)(source_consSumCtors np cs env)`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CTORS_FOLD_MODEL];ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_NAT_CERTIFIED_CONSERVATIVE;MATCH_MP_TAC SOURCE_WF_CERTIFIED_CONSERVATIVE] THEN
  MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_CTORS_LOOKUP_GROWTH;SOURCE_CTORS_NATIVE_REFLECT]);;
let source_ctor_native_install_theorems=[
 "SOURCE_CTORS_LOOKUP_GROWTH",SOURCE_CTORS_LOOKUP_GROWTH;
 "SOURCE_CTORS_NATIVE_REFLECT",SOURCE_CTORS_NATIVE_REFLECT;
 "SOURCE_CTORS_NATIVE_CERTIFICATES",SOURCE_CTORS_NATIVE_CERTIFICATES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR NATIVE INSTALL VERIFIED] %s\n%!" name)source_ctor_native_install_theorems;;
