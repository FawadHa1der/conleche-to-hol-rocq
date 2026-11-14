(* The stored operator's laws are retained separately from its source data.
   Accessibility is bounded support of the actual raw field/result fit;
   the fixed point and monotonicity are derived rather than recorded. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Set_theory_tuple;;
open Set_model_access;;
open Source_recursive_fields;;
open Source_stored_lfp_data;;
let SOURCE_LFP_FIBRE = new_definition
 `source_lfpFibre S D phi params <=> !X.
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi params)X ==>
   !m idx x. m<source_lfpWidth D /\ st_mem S idx(source_lfpIndexSpace S D phi params m) ==>
   (st_mem S x(st_app S(source_lfpOperator D phi params X m)idx) <=>
    ?j xs. source_lfpFit S D phi params X m idx j xs /\ x=source_lfpInjection D phi m j xs)`;;
let SOURCE_LFP_ACCESSIBLE = new_definition
 `source_lfpAccessible S D phi params <=> ?bound.
   source_smallAt S(source_lfpLevel D phi)bound /\
   source_ctorFitAcc S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
    (source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexLevel D phi)(source_lfpIndexSpace S D phi params)
    (source_lfpFrame S D phi params)(source_lfpFields D)(source_lfpResults D)bound`;;
let SOURCE_LFP_CORE = new_definition
 `source_lfpCore S D <=> !phi params. source_lfpParamSat S D phi params ==>
   c_mapsTuple(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi params)
    (source_lfpOperator D phi params) /\ source_lfpAccessible S D phi params /\ source_lfpFibre S D phi params`;;
let SOURCE_LFP_OPERATOR_ACCESS = prove
 (`!S D phi params. SetTheory S /\ source_lfpAccessible S D phi params /\ source_lfpFibre S D phi params ==>
   c_accW(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi params)
    (source_lfpOperator D phi params)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_ACCESSIBLE;SOURCE_LFP_FIBRE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `bound:V` STRIP_ASSUME_TAC)(LABEL_TAC "fibre"))) THEN
  REWRITE_TAC[c_accW] THEN EXISTS_TAC `bound:V` THEN
  ASM_REWRITE_TAC[GSYM st_mem;GSYM st_tg;GSYM SOURCE_SMALL_AT] THEN
  REWRITE_TAC[c_accTuple;GSYM st_mem;GSYM st_app] THEN X_GEN_TAC `X:num->V` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`idx:V`;`x:V`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?j xs. source_lfpFit S D phi params X m idx j xs /\ x=source_lfpInjection D phi m j xs`
   (X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `xs:V list` STRIP_ASSUME_TAC)) THENL
   [USE_THEN "fibre"(fun th ->
      let th1=MATCH_MP(SPEC `X:num->V` th)
        (ASSUME `c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi params)X`) in
      let th2=MATCH_MP(SPECL[`m:num`;`idx:V`;`x:V`]th1)
        (CONJ(ASSUME `m<source_lfpWidth D`)(ASSUME `st_mem S idx(source_lfpIndexSpace S D phi params m)`)) in
      MATCH_MP_TAC(fst(EQ_IMP_RULE th2))) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `source_lfpFit S D phi params X m idx j xs` THEN REWRITE_TAC[SOURCE_LFP_FIT] THEN
  DISCH_THEN(X_CHOOSE_TAC `fs:kexpr list`) THEN
  UNDISCH_TAC `source_ctorFitAcc S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
    (source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexLevel D phi)(source_lfpIndexSpace S D phi params)
    (source_lfpFrame S D phi params)(source_lfpFields D)(source_lfpResults D)bound` THEN
  REWRITE_TAC[SOURCE_CTOR_FIT_ACC] THEN DISCH_THEN(MP_TAC o SPEC `X:num->V`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL[`m:num`;`idx:V`;`j:num`;`fs:kexpr list`;`xs:V list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `b:V`(X_CHOOSE_THEN `g:V->num#V#V` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`b:V`;`g:V->num#V#V`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `Y:num->V` THEN STRIP_TAC THEN
  USE_THEN "fibre"(fun th ->
    let th1=MATCH_MP(SPEC `Y:num->V` th)
      (ASSUME `c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi params)Y`) in
    let th2=MATCH_MP(SPECL[`m:num`;`idx:V`;`source_lfpInjection D phi m j xs`]th1)
      (CONJ(ASSUME `m<source_lfpWidth D`)(ASSUME `st_mem S idx(source_lfpIndexSpace S D phi params m)`)) in
    MATCH_MP_TAC(snd(EQ_IMP_RULE th2))) THEN MAP_EVERY EXISTS_TAC[`j:num`;`xs:V list`] THEN
  ASM_REWRITE_TAC[SOURCE_LFP_FIT] THEN EXISTS_TAC `fs:kexpr list` THEN ASM_MESON_TAC[]);;
let SOURCE_LFP_CORE_MONO = prove
 (`!S D phi params. SetTheory S /\ source_lfpCore S D /\ source_lfpParamSat S D phi params ==>
   c_monoTuple(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi params)
    (source_lfpOperator D phi params)`,
  REWRITE_TAC[SOURCE_LFP_CORE] THEN MESON_TAC[SOURCE_LFP_OPERATOR_ACCESS;C_ACCW_MONO]);;
let SOURCE_LFP_CORE_CLOSED = prove
 (`!S D phi params. SetTheory S /\ source_lfpCore S D /\ source_lfpParamSat S D phi params ==>
   ?l. c_isClosedTuple(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi params)
    (source_lfpOperator D phi params)l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_CORE] THEN STRIP_TAC THEN
  MATCH_MP_TAC C_ACCW_CLOSED THEN ASM_REWRITE_TAC[GSYM SET_THEORY] THEN
  ASM_MESON_TAC[SOURCE_LFP_OPERATOR_ACCESS]);;
let SOURCE_LFP_CORE_CARRIER_CASE = prove
 (`!S D phi params m idx x. SetTheory S /\ source_lfpCore S D /\ source_lfpParamSat S D phi params /\
   m<source_lfpWidth D /\ st_mem S idx(source_lfpIndexSpace S D phi params m) ==>
   (st_mem S x(st_app S(source_lfpCarrier S D phi params m)idx) <=>
    ?j xs. source_lfpFit S D phi params(source_lfpCarrier S D phi params)m idx j xs /\
      x=source_lfpInjection D phi m j xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_app S(source_lfpCarrier S D phi params m)idx=
    st_app S(source_lfpOperator D phi params(source_lfpCarrier S D phi params)m)idx` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN REWRITE_TAC[SOURCE_LFP_CARRIER;st_app] THEN
    MATCH_MP_TAC C_APP_LFPTUPLE_EQ THEN ASM_REWRITE_TAC[GSYM SET_THEORY;GSYM st_mem] THEN
    ASM_MESON_TAC[SOURCE_LFP_CORE;SOURCE_LFP_CORE_MONO;SOURCE_LFP_CORE_CLOSED];
    ASM_MESON_TAC[SOURCE_LFP_CORE;SOURCE_LFP_FIBRE;SOURCE_LFP_CARRIER_TYPED]]);;
let source_stored_lfp_access_theorems=[
 "SOURCE_LFP_OPERATOR_ACCESS",SOURCE_LFP_OPERATOR_ACCESS;
 "SOURCE_LFP_CORE_MONO",SOURCE_LFP_CORE_MONO;
 "SOURCE_LFP_CORE_CLOSED",SOURCE_LFP_CORE_CLOSED;
 "SOURCE_LFP_CORE_CARRIER_CASE",SOURCE_LFP_CORE_CARRIER_CASE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED LFP ACCESS VERIFIED] %s\n%!" name)source_stored_lfp_access_theorems;;
