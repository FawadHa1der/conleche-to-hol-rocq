(* A fitted true owner index vector gives the executed callee's frozen
   fit through the checked tag's exact data, levels and parameter prefix.
   The packed index is never inverted. *)
open Con_leche;;
open Source_class_frame_compatibility;;
open Source_class_compatible_indices;;
open Source_checked_class_tag;;
open Source_graph_caller_tag;;
open Source_container_index_agreement;;
open Source_positivity_graph_relation;;
let SOURCE_CLASS_COMPATIBLE_FIT_FROM_OWNER = prove
 (`!S env count data levels params member D phi frame m c values.
   source_lfpFormerSyntax D env /\ m<source_lfpMembers D /\
   source_classCompatible count data levels params member D phi frame m c /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi frame(source_lfpIndices D m)values ==>
   source_spineFit S(source_lfpFrozenValues(data c))(source_lfpFrozenEnv(data c))(levels c)(params c)
    (source_lfpIndices(data c)(member c))values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_classCompatible count data (levels:num->kname->num) params (member:num->num) D phi frame m c`) THEN
  REWRITE_TAC[SOURCE_CLASS_COMPATIBLE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
    ((params:num->num->V)c)frame(source_lfpIndices D m)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_SAME_PARAMETERS_INDICES THEN EXISTS_TAC `env:kenv` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL[`source_lfpIndices D m`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
   `phi:kname->num`;`(params:num->num->V)c`;`frame:num->V`;`values:V list`]
   (REWRITE_RULE[RIGHT_IMP_FORALL_THM]SOURCE_TELE_EQ_SPINE)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(fun th->MATCH_MP_TAC(snd(EQ_IMP_RULE th))) THEN FIRST_ASSUM ACCEPT_TAC]);;
let SOURCE_CHECKED_CLASS_TAG_FIT_FROM_OWNER = prove
 (`!S originalEnv count data levels params member r env p tys ctx prog us ds majors D phi frame m idx y c values.
   SetTheory S /\ source_lfpFormerSyntax D originalEnv /\ m<source_lfpMembers D /\
   source_checkedClassTag S count data levels params member r env p tys ctx prog us ds majors
    D phi frame m idx y(c_unionTagged(st_core S)c idx y) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi frame(source_lfpIndices D m)values ==>
   source_spineFit S(source_lfpFrozenValues(data c))(source_lfpFrozenEnv(data c))(levels c)(params c)
    (source_lfpIndices(data c)(member c))values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`count:num`;`data:num->source_lfp_datum`;`levels:num->kname->num`;
   `params:num->num->V`;`member:num->num`;`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;
   `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`us:klevel list`;`ds:kexpr list`;`majors:num->source_target_major`;
   `D:source_lfp_datum`;`phi:kname->num`;`frame:num->V`;`m:num`;`idx:V`;`y:V`;`c_unionTagged(st_core S)c idx y`]
   SOURCE_CHECKED_CLASS_TAG_INDEX) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   SIMP_TAC[ASSUME `SetTheory S`;SOURCE_GRAPH_CALLER_TAG_TAGGED] THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(K ALL_TAC))] THEN
  MATCH_MP_TAC SOURCE_CLASS_COMPATIBLE_FIT_FROM_OWNER THEN
  MAP_EVERY EXISTS_TAC[`originalEnv:kenv`;`count:num`;`D:source_lfp_datum`;`phi:kname->num`;`frame:num->V`;`m:num`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_POS_CHECKED_CLASS_TAG_FIT_FROM_OWNER = prove
 (`!S cval env phi ctx blocks current rows initial dt target count data levels params member
   r compareEnv p tys majors b m idx y c values.
   SetTheory S /\ source_lfpFormerSyntax(source_posDatum blocks current rows b)env /\
   m<source_lfpMembers(source_posDatum blocks current rows b) /\
   source_posCheckedClassTag S cval env phi ctx blocks current rows initial dt target
    count data levels params member r compareEnv p tys majors b m idx y(c_unionTagged(st_core S)c idx y) /\
   source_spineFit S(source_lfpFrozenValues(source_posDatum blocks current rows b))
    (source_lfpFrozenEnv(source_posDatum blocks current rows b))(source_posLevels blocks current rows phi b)
    (source_posTrueFrame S cval env phi ctx rows initial dt target b)
    (source_lfpIndices(source_posDatum blocks current rows b)m)values ==>
   source_spineFit S(source_lfpFrozenValues(data c))(source_lfpFrozenEnv(data c))(levels c)(params c)
    (source_lfpIndices(data c)(member c))values`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_CHECKED_CLASS_TAG] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CHECKED_CLASS_TAG_FIT_FROM_OWNER THEN
  MAP_EVERY EXISTS_TAC[`env:kenv`;`count:num`;`r:source_calls`;`compareEnv:kenv`;`p:source_block_shape`;
   `tys:kexpr list`;`ctx:source_nest_ctx`;`source_posAncestor rows b`;
   `if b=0 then MAP LParam(source_ctxLps ctx) else source_keyLevels(source_posKey(source_posIndexedNode rows b))`;
   `if b=0 then source_ctxParams ctx else source_keyArgs(source_posKey(source_posIndexedNode rows b))`;
   `majors:num->source_target_major`;`source_posDatum blocks current rows b`;`source_posLevels blocks current rows phi b`;
   `source_posTrueFrame S cval env phi ctx rows initial dt target b`;`m:num`;`idx:V`;`y:V`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_checked_class_fit_from_owner_theorems=[
 "SOURCE_CLASS_COMPATIBLE_FIT_FROM_OWNER",SOURCE_CLASS_COMPATIBLE_FIT_FROM_OWNER;
 "SOURCE_CHECKED_CLASS_TAG_FIT_FROM_OWNER",SOURCE_CHECKED_CLASS_TAG_FIT_FROM_OWNER;
 "SOURCE_POS_CHECKED_CLASS_TAG_FIT_FROM_OWNER",SOURCE_POS_CHECKED_CLASS_TAG_FIT_FROM_OWNER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED CLASS FIT FROM OWNER VERIFIED] %s\n%!" name)source_checked_class_fit_from_owner_theorems;;
