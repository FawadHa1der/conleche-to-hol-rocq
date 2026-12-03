(* Actual callee index fits transfer to the occurrence owner's frozen
   index telescope. The semantic index value itself keeps exactly the
   same stored packing level, including proof-valued indices. *)
open Con_leche;;
open Source_class_frame_compatibility;;
open Source_stored_base_frames;;
open Source_container_index_agreement;;
open Source_class_union;;
let SOURCE_LFP_SAME_PARAMETERS_INDICES = prove
 (`!S D env phi first second m. source_lfpFormerSyntax D env /\ m<source_lfpMembers D /\
   source_lfpSameParameters D first second ==>
   source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi first second(source_lfpIndices D m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_lfpSameParameters D first second` THEN REWRITE_TAC[SOURCE_LFP_SAME_PARAMETERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `values:V list`(X_CHOOSE_THEN `base:num->V`(X_CHOOSE_THEN `base':num->V` STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[ASSUME `first=source_consValues values base`;ASSUME `second=source_consValues values base'`] THEN
  MATCH_MP_TAC SOURCE_LFP_INDICES_BASE THEN EXISTS_TAC `env:kenv` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_CLASS_COMPATIBLE_INDEX_FIT = prove
 (`!S env count data levels params member D phi frame m c values.
   source_lfpFormerSyntax D env /\ m<source_lfpMembers D /\
   source_classCompatible count data levels params member D phi frame m c /\
   source_spineFit S(source_lfpFrozenValues(data c))(source_lfpFrozenEnv(data c))(levels c)(params c)
    (source_lfpIndices(data c)(member c))values ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi frame(source_lfpIndices D m)values /\
   source_classPoint S data levels member c values=source_tupW S(source_lfpIndexLevel D phi m)values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_classCompatible count data (levels:num->kname->num) params (member:num->num) D phi frame m c` THEN
  REWRITE_TAC[SOURCE_CLASS_COMPATIBLE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
    ((params:num->num->V)c)frame(source_lfpIndices D m)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_SAME_PARAMETERS_INDICES THEN EXISTS_TAC `env:kenv` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL[`source_lfpIndices D m`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
     `phi:kname->num`;`(params:num->num->V)c`;`frame:num->V`;`values:V list`](REWRITE_RULE[RIGHT_IMP_FORALL_THM]SOURCE_TELE_EQ_SPINE)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(fun th -> MATCH_MP_TAC(fst(EQ_IMP_RULE th)))] THEN
    FIRST_ASSUM(fun th -> let th'=REWRITE_RULE[ASSUME `(data:num->source_lfp_datum)c=D`;
      ASSUME `(levels:num->kname->num)c=phi`;ASSUME `(member:num->num)c=m`]th in ACCEPT_TAC th');
    ASM_REWRITE_TAC[SOURCE_CLASS_POINT]]);;
let source_class_compatible_indices_theorems=[
 "SOURCE_LFP_SAME_PARAMETERS_INDICES",SOURCE_LFP_SAME_PARAMETERS_INDICES;
 "SOURCE_CLASS_COMPATIBLE_INDEX_FIT",SOURCE_CLASS_COMPATIBLE_INDEX_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS COMPATIBLE INDICES VERIFIED] %s\n%!" name)source_class_compatible_indices_theorems;;
