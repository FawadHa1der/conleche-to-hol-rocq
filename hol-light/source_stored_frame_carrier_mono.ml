(* Cross-parameter carrier inclusion follows from the constructed stored
   least fixed point and full constructor preservation at the target carrier. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Set_theory_tuple;;
open Source_stored_lfp_data;;
open Source_stored_lfp_access;;
let SOURCE_LFP_FRAME_CARRIER_MONO = prove
 (`!S D phi rho sigma.
   SetTheory S /\ source_lfpCore S D /\ source_lfpParamSat S D phi rho /\ source_lfpParamSat S D phi sigma /\
   (!m. m<source_lfpWidth D ==> source_lfpIndexSpace S D phi rho m=source_lfpIndexSpace S D phi sigma m) /\
   (!m idx j xs. m<source_lfpWidth D /\ st_mem S idx(source_lfpIndexSpace S D phi rho m) /\
    source_lfpFit S D phi rho(source_lfpCarrier S D phi sigma)m idx j xs ==>
    source_lfpFit S D phi sigma(source_lfpCarrier S D phi sigma)m idx j xs) ==>
   c_tupleLe(st_core S)(source_lfpWidth D)(source_lfpIndexSpace S D phi rho)
    (source_lfpCarrier S D phi rho)(source_lfpCarrier S D phi sigma)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)
    (source_lfpIndexSpace S D phi rho)(source_lfpCarrier S D phi sigma)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`phi:kname->num`;`sigma:num->V`]SOURCE_LFP_CARRIER_TYPED) THEN
    ASM_REWRITE_TAC[c_inTupleSpace] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpFibre S D phi rho` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CORE];ALL_TAC] THEN
  SUBGOAL_THEN `c_isClosedTuple(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)
    (source_lfpIndexSpace S D phi rho)(source_lfpOperator D phi rho)(source_lfpCarrier S D phi sigma)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[c_isClosedTuple] THEN REWRITE_TAC[c_tupleLe;c_famLe;c_subset;GSYM st_mem;GSYM st_app] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN X_GEN_TAC `idx:V` THEN DISCH_TAC THEN X_GEN_TAC `y:V` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?j xs. source_lfpFit S D phi rho(source_lfpCarrier S D phi sigma)m idx j xs /\
      y=source_lfpInjection D phi m j xs` (X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `xs:V list` STRIP_ASSUME_TAC)) THENL
     [UNDISCH_TAC `source_lfpFibre S D phi rho` THEN REWRITE_TAC[SOURCE_LFP_FIBRE] THEN
      DISCH_THEN(MP_TAC o SPEC `source_lfpCarrier S D phi sigma`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL[`m:num`;`idx:V`;`y:V`]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`phi:kname->num`;`sigma:num->V`;`m:num`;`idx:V`;`y:V`]
      SOURCE_LFP_CORE_CARRIER_CASE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o snd o EQ_IMP_RULE) THEN MAP_EVERY EXISTS_TAC[`j:num`;`xs:V list`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MP_TAC(ISPECL[`st_core S`;`source_lfpLevel D phi`;`source_lfpWidth D`;`source_lfpIndexSpace S D phi rho`;
     `source_lfpOperator D phi rho`;`source_lfpCarrier S D phi sigma`]C_LFPTUPLE_LE) THEN
    ASM_REWRITE_TAC[GSYM SET_THEORY;GSYM SOURCE_LFP_CARRIER]]);;
let source_stored_frame_carrier_mono_theorems=["SOURCE_LFP_FRAME_CARRIER_MONO",SOURCE_LFP_FRAME_CARRIER_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED FRAME CARRIER MONO VERIFIED] %s\n%!" name)source_stored_frame_carrier_mono_theorems;;
