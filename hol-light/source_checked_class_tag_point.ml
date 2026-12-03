(* The executed tagged relation fixes the stored packing level. This
   transfers exact index values without assuming tuple injectivity. *)
open Con_leche;;
open Source_checked_class_tag;;
open Source_class_frame_compatibility;;
open Source_graph_caller_tag;;
open Source_class_union;;
open Source_positivity_graph_relation;;
let SOURCE_CHECKED_CLASS_TAG_POINT = prove
 (`!S count data levels params member r env p tys ctx prog us ds majors D phi frame m idx y c values.
   SetTheory S /\
   source_checkedClassTag S count data levels params member r env p tys ctx prog us ds majors
    D phi frame m idx y(c_unionTagged(st_core S)c idx y) ==>
   source_classPoint S data levels member c values=source_tupW S(source_lfpIndexLevel D phi m)values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`count:num`;`data:num->source_lfp_datum`;`levels:num->kname->num`;
   `params:num->num->V`;`member:num->num`;`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;
   `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`us:klevel list`;`ds:kexpr list`;`majors:num->source_target_major`;
   `D:source_lfp_datum`;`phi:kname->num`;`frame:num->V`;`m:num`;`idx:V`;`y:V`;`c_unionTagged(st_core S)c idx y`]
   SOURCE_CHECKED_CLASS_TAG_INDEX) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   SIMP_TAC[ASSUME `SetTheory S`;SOURCE_GRAPH_CALLER_TAG_TAGGED] THEN
   DISCH_THEN(CONJUNCTS_THEN2(MP_TAC o REWRITE_RULE[SOURCE_CLASS_COMPATIBLE])(K ALL_TAC)) THEN
   STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_CLASS_POINT]]);;
let SOURCE_POS_CHECKED_CLASS_TAG_POINT = prove
 (`!S cval env phi ctx blocks current rows initial dt target count data levels params member
   r compareEnv p tys majors b m idx y c values.
   SetTheory S /\ source_posCheckedClassTag S cval env phi ctx blocks current rows initial dt target
    count data levels params member r compareEnv p tys majors b m idx y(c_unionTagged(st_core S)c idx y) ==>
   source_classPoint S data levels member c values=
    source_tupW S(source_lfpIndexLevel(source_posDatum blocks current rows b)(source_posLevels blocks current rows phi b)m)values`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_CHECKED_CLASS_TAG] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CHECKED_CLASS_TAG_POINT THEN
  MAP_EVERY EXISTS_TAC[`count:num`;`params:num->num->V`;`r:source_calls`;`compareEnv:kenv`;`p:source_block_shape`;
   `tys:kexpr list`;`ctx:source_nest_ctx`;`source_posAncestor rows b`;
   `if b=0 then MAP LParam(source_ctxLps ctx) else source_keyLevels(source_posKey(source_posIndexedNode rows b))`;
   `if b=0 then source_ctxParams ctx else source_keyArgs(source_posKey(source_posIndexedNode rows b))`;
   `majors:num->source_target_major`;`source_posTrueFrame S cval env phi ctx rows initial dt target b`;`idx:V`;`y:V`] THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_checked_class_tag_point_theorems=[
 "SOURCE_CHECKED_CLASS_TAG_POINT",SOURCE_CHECKED_CLASS_TAG_POINT;
 "SOURCE_POS_CHECKED_CLASS_TAG_POINT",SOURCE_POS_CHECKED_CLASS_TAG_POINT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED CLASS TAG POINT VERIFIED] %s\n%!" name)source_checked_class_tag_point_theorems;;
