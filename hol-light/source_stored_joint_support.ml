(* Actual constructor-fit supports, before occurrence filtering, imply
   joint accessibility of the stored operator. This is the interface
   supplied by the nested telescope induction and finite row assembly. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Set_model_param_access;;
open Source_stored_group_filter;;
open Source_stored_lfp_access;;
let SOURCE_LFP_RAW_JOINT_SUPPORT = new_definition
 `source_lfpRawJointSupport S D phi key grp q valid rel bound <=>
   !rho X m idx j xs. valid rho /\
    c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi((key:(num->V)->num->V)rho))X /\
    m<source_lfpWidth D /\ m<source_lfpMembers D /\ st_mem S idx(source_lfpIndexSpace S D phi((key:(num->V)->num->V)rho)m) /\
    source_lfpFit S D phi((key:(num->V)->num->V)rho)X m idx j xs ==>
    ?b g:V->num#V list#V. c_subset(st_core S)b(bound rho) /\
     (!z. st_mem S z b ==> source_occAdm(source_lfpGroupOccurrence D grp q)(g z) /\
       source_occHolds S(source_lfpGroupFrame S D phi key grp rho X)(g z)) /\
     (!rho' Y. rel rho rho' /\ valid rho' /\
       c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi((key:(num->V)->num->V)rho'))Y /\
       (!z. st_mem S z b ==> source_occHolds S(source_lfpGroupFrame S D phi key grp rho' Y)(g z)) ==>
       source_lfpFit S D phi((key:(num->V)->num->V)rho')Y m idx j xs)`;;
let SOURCE_LFP_JOINT_OPERATOR_SUPPORT = prove
 (`!S D phi key grp q valid rel bound. SetTheory S /\ source_lfpMembers D<=source_lfpWidth D /\
   (!n. MEM n(MAP FST grp) ==> MEM n(source_lfpNames D)) /\
   (!rho rho' m. rel rho rho' /\ m<source_lfpMembers D ==>
     source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi((key:(num->V)->num->V)rho)(key rho')(source_lfpIndices D m)) /\
   (!rho. valid rho ==> source_lfpFibre S D phi((key:(num->V)->num->V)rho)) /\
   source_lfpRawJointSupport S D phi key grp q valid rel bound ==>
   c_accJointGroup(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)
    (\rho. source_lfpIndexSpace S D phi((key:(num->V)->num->V)rho))(\rho. source_lfpOperator D phi((key:(num->V)->num->V)rho))bound
    (source_lfpGroupHeld S q)rel valid(\m. m<source_lfpMembers D)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_accJointGroup;GSYM st_mem;GSYM st_app] THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`X:num->V`;`m:num`;`idx:V`;`x:V`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?j xs. source_lfpFit S D phi((key:(num->V)->num->V)rho)X m idx j xs /\ x=source_lfpInjection D phi m j xs`
    (X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `xs:V list` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_LFP_FIBRE];ALL_TAC] THEN
  UNDISCH_TAC `source_lfpRawJointSupport S D phi key grp q valid rel bound` THEN
  REWRITE_TAC[SOURCE_LFP_RAW_JOINT_SUPPORT] THEN
  DISCH_THEN(MP_TAC o SPECL[`rho:num->V`;`X:num->V`;`m:num`;`idx:V`;`j:num`;`xs:V list`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:V`(X_CHOOSE_THEN `g:V->num#V list#V`
    (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(LABEL_TAC "raw_keep"))))) THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`phi:kname->num`;`key:(num->V)->num->V`;
    `grp:(kname#kexpr)list`;`q:num->num->bool`;`rho:num->V`;`X:num->V`;`b:V`;`g:V->num#V list#V`]
    SOURCE_LFP_GROUP_FILTER_DECODED) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(LABEL_TAC "decode_keep"))) THEN
  MAP_EVERY EXISTS_TAC[`source_lfpGroupFilter S D phi key grp rho b g`;
    `\z:V. source_lfpGroupDecode S D phi grp(g z)`] THEN
  REWRITE_TAC[GSYM SOURCE_LFP_GROUP_ITEM] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[c_subset];ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC[`rho':num->V`;`Y:num->V`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z. st_mem S z b ==> source_occHolds S(source_lfpGroupFrame S D phi key grp rho' Y)((g:V->num#V list#V)z)` ASSUME_TAC THENL
   [USE_THEN "decode_keep"(MATCH_MP_TAC o SPECL[`rho':num->V`;`Y:num->V`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpFit S D phi((key:(num->V)->num->V)rho')Y m idx j xs` ASSUME_TAC THENL
   [USE_THEN "raw_keep"(MATCH_MP_TAC o SPECL[`rho':num->V`;`Y:num->V`]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S idx(source_lfpIndexSpace S D phi((key:(num->V)->num->V)rho')m)` ASSUME_TAC THENL
   [SUBGOAL_THEN `source_lfpIndexSpace S D phi((key:(num->V)->num->V)rho')m=source_lfpIndexSpace S D phi((key:(num->V)->num->V)rho)m` SUBST1_TAC THENL
     [REWRITE_TAC[SOURCE_LFP_INDEX_SPACE] THEN ASM_MESON_TAC[SOURCE_TELE_EQ_TOWER];ASM_REWRITE_TAC[]];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_LFP_FIBRE]);;
let source_stored_joint_support_theorems=[
 "SOURCE_LFP_JOINT_OPERATOR_SUPPORT",SOURCE_LFP_JOINT_OPERATOR_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED JOINT SUPPORT VERIFIED] %s\n%!" name)source_stored_joint_support_theorems;;
