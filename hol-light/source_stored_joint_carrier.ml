(* The actual stored carrier inherits bounded outer-occurrence support
   from the raw source constructor supports. The operator and fixed point
   are exactly the datum's installed primitive definitions. *)
open Con_leche;;
open Set_model_param_support;;
open Set_model_param_access;;
open Source_stored_joint_support;;
let SOURCE_LFP_JOINT_CARRIER_SUPPORT = prove
 (`!S D phi key grp q valid rel bound. SetTheory S /\ source_lfpCore S D /\
   source_lfpMembers D<=source_lfpWidth D /\
   (!n. MEM n(MAP FST grp) ==> MEM n(source_lfpNames D)) /\
   (!rho rho' m. rel rho rho' /\ m<source_lfpMembers D ==>
     source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(key rho)(key rho')(source_lfpIndices D m)) /\
   (!rho. valid rho ==> source_lfpParamSat S D phi(key rho)) /\
   source_lfpRawJointSupport S D phi key grp q valid rel bound ==>
   !rho m idx x. valid rho /\ m<source_lfpMembers D /\ st_mem S idx(source_lfpIndexSpace S D phi(key rho)m) /\
    st_mem S x(st_app S(source_lfpCarrier S D phi(key rho)m)idx) ==>
    c_parameterSupport(st_core S)(bound rho)(source_lfpGroupHeld S q)rel valid rho
     (\rho'. st_mem S x(st_app S(source_lfpCarrier S D phi(key rho')m)idx))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `c_accJointGroup(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)
    (\rho:num->V. source_lfpIndexSpace S D phi((key:(num->V)->num->V)rho))
    (\rho:num->V. source_lfpOperator D phi(key rho))bound(source_lfpGroupHeld S q)rel valid(\m. m<source_lfpMembers D)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_JOINT_OPERATOR_SUPPORT THEN EXISTS_TAC `grp:(kname#kexpr)list` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_CORE];ALL_TAC] THEN
  MP_TAC(ISPECL[`st_core S:V set_core`;`source_lfpLevel D phi`;`source_lfpWidth D`;
    `\rho:num->V. source_lfpIndexSpace S D phi((key:(num->V)->num->V)rho)`;
    `\rho:num->V. source_lfpOperator D phi((key:(num->V)->num->V)rho)`;
    `bound:(num->V)->V`;`source_lfpGroupHeld S q`;`rel:(num->V)->(num->V)->bool`;
    `valid:(num->V)->bool`;`\m. m<source_lfpMembers D`]C_LFPTUPLE_PARAMETER_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM SET_THEORY] THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LFP_INDEX_SPACE] THEN
      ASM_MESON_TAC[SOURCE_TELE_EQ_TOWER];
      REPEAT STRIP_TAC THEN ASM_MESON_TAC[SOURCE_LFP_CORE_CLOSED;SOURCE_LFP_CORE_MONO;SOURCE_LFP_CORE]];ALL_TAC] THEN
  REWRITE_TAC[GSYM SOURCE_LFP_CARRIER;GSYM st_mem;GSYM st_app] THEN
  DISCH_THEN(LABEL_TAC "parameter_support") THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`m:num`;`idx:V`;`x:V`] THEN STRIP_TAC THEN
  USE_THEN "parameter_support"(MATCH_MP_TAC o SPECL[`rho:num->V`;`m:num`;`idx:V`;`x:V`]) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LTE_TRANS]);;
let SOURCE_LFP_JOINT_CARRIER_ACCESS = prove
 (`!S D phi key grp q valid rel bound. SetTheory S /\ source_lfpCore S D /\
   source_lfpMembers D<=source_lfpWidth D /\
   (!n. MEM n(MAP FST grp) ==> MEM n(source_lfpNames D)) /\
   (!rho rho' m. rel rho rho' /\ m<source_lfpMembers D ==>
     source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(key rho)(key rho')(source_lfpIndices D m)) /\
   (!rho. valid rho ==> source_lfpParamSat S D phi(key rho)) /\
   source_lfpRawJointSupport S D phi key grp q valid rel bound ==>
   !rho m idx x. valid rho /\ m<source_lfpMembers D /\ st_mem S idx(source_lfpIndexSpace S D phi(key rho)m) /\
    st_mem S x(st_app S(source_lfpCarrier S D phi(key rho)m)idx) ==>
    ?b g:V->num#V list#V. c_subset(st_core S)b(c_accPaths(st_core S)(bound rho)) /\
     (!z. st_mem S z b ==> source_occAdm q(g z) /\ source_occHolds S rho(g z)) /\
     (!rho'. rel rho rho' /\ valid rho' /\ (!z. st_mem S z b ==> source_occHolds S rho'(g z)) ==>
       st_mem S x(st_app S(source_lfpCarrier S D phi(key rho')m)idx))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`phi:kname->num`;`key:(num->V)->num->V`;
    `grp:(kname#kexpr)list`;`q:num->num->bool`;`valid:(num->V)->bool`;`rel:(num->V)->(num->V)->bool`;`bound:(num->V)->V`]
    SOURCE_LFP_JOINT_CARRIER_SUPPORT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`rho:num->V`;`m:num`;`idx:V`;`x:V`]) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[c_parameterSupport;SOURCE_LFP_GROUP_HELD;GSYM st_mem] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:V`(X_CHOOSE_THEN `g:V->num#V list#V` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`b:V`;`g:V->num#V list#V`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_stored_joint_carrier_theorems=[
 "SOURCE_LFP_JOINT_CARRIER_SUPPORT",SOURCE_LFP_JOINT_CARRIER_SUPPORT;
 "SOURCE_LFP_JOINT_CARRIER_ACCESS",SOURCE_LFP_JOINT_CARRIER_ACCESS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED JOINT CARRIER VERIFIED] %s\n%!" name)source_stored_joint_carrier_theorems;;
