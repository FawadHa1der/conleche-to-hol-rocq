(* Additive source-only converse representation at one selected actual tag.
   The index list is existential: only the outer union tag is injective.
   The complete generated fit and graph-value application are derived from
   fitted-union membership and the explicit generated/former metadata.
   No GraphRecKit, recursion endpoint, fuel bound or tuple injectivity is
   assumed. This file has not been compiled or accepted by a HOL runtime. *)
open Con_leche;;
open Checker_foundation;;
open Source_union_rec;;
open Source_class_union;;
open Source_fitted_class_union;;
open Source_generated_call_callee;;
open Source_generated_stored_maps;;
open Source_recursor_stored_return;;
open Source_hole_spines;;
open Source_hole_telescope;;
open Source_recursor_value;;
open Source_graph_recursor_value;;

let SOURCE_FITTED_TAG_RECURSOR_REPRESENTATIVE = prove
 (`!S cval env blocks phi rho g rd c slot fvs major ty prefix cv caps i v.
 let tag=source_callRecursor rd c in
 let data=source_storedClassData blocks g rd in
 let levels=source_storedClassLevels blocks g rd phi in
 let params=source_storedClassParams S cval env phi rho prefix g rd in
 let member=source_storedClassMember blocks g rd in
 let D=data tag in let m=member tag in
 let own=source_getDefault(source_genClasses g)c source_defaultMajor in
 let domain=source_fittedClassUnion S(LENGTH(source_readClasses rd))data levels params member in
 SetTheory S /\ EnvModel_pred S env cval /\
 MEM c(source_readClasses rd) /\ source_generationReady g /\
 source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
 source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME slot /\
 source_classGenRecTy g c=SOME ty /\
 GradedDenoted S cval env(source_readAt 0 ty)phi rho /\
 source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
 source_lfpFormerEntry D env m(source_majorInd own)cv caps /\
 source_lfpFormerValues S D env cval /\
 source_nthOption(source_lfpNames D)m=SOME(source_majorInd own) /\
 source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
 cv_lparams cv=source_lfpLparams D /\
 LENGTH(source_majorLevels own)=LENGTH(cv_lparams cv) /\
 source_getDefault(source_genFormerTys g)c(EBVar 0)=
  source_instantiateLevels(cv_lparams cv)(source_majorLevels own)(cv_type cv) /\
 LENGTH(source_majorArgs own)=LENGTH(source_lfpParams D) /\
 source_majorNumIndices own=LENGTH(source_lfpIndices D m) /\
 st_mem S(c_unionTagged(st_core S)tag i v)domain ==>
 ?indices.
  i=source_classPoint S data levels member tag indices /\
  LENGTH prefix=LENGTH(source_genPrefix g) /\ LENGTH indices=LENGTH fvs /\
  source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
   (levels tag)(params tag)(source_lfpIndices D m)indices /\
  source_spineFit S cval env phi rho(source_recursorFields g fvs major)
   (APPEND prefix(APPEND indices[v])) /\
  spine_apps S(source_graphRecursorValue S cval env blocks phi rho g rd c fvs major)
   (APPEND prefix(APPEND indices[v]))=
   source_fittedGraphAt S cval env blocks phi rho g rd prefix
    (c_unionTagged(st_core S)tag i v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MAP_EVERY ABBREV_TAC
   [`tag=source_callRecursor rd c`;
    `data=source_storedClassData blocks g rd`;
    `levels=source_storedClassLevels blocks g rd phi`;
    `params=source_storedClassParams S cval env phi rho prefix g rd`;
    `member=source_storedClassMember blocks g rd`;
    `D=(data:num->source_lfp_datum)tag`;
    `m=(member:num->num)tag`;
    `own=source_getDefault(source_genClasses g)c source_defaultMajor`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `source_callClass rd tag=c` ASSUME_TAC THENL
   [EXPAND_TAC "tag" THEN ASM_MESON_TAC[SOURCE_CALL_RECURSOR_CLASS];ALL_TAC] THEN
  SUBGOAL_THEN `source_storedClassMajor g rd tag=own` ASSUME_TAC THENL
   [EXPAND_TAC "own" THEN ASM_REWRITE_TAC[SOURCE_STORED_CLASS_MAJOR];ALL_TAC] THEN
  SUBGOAL_THEN
   `(levels:num->kname->num)tag=Level_substFn phi(cv_lparams cv)(source_majorLevels own) /\
    (params:num->num->V)tag=source_consValues
     (MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))
      (source_majorArgs own))(\i. st_empty S)`
   STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["levels";"params";"D";"data";"own"] THEN
    ASM_REWRITE_TAC[SOURCE_STORED_CLASS_LEVELS;SOURCE_STORED_CLASS_PARAMS;SOURCE_STORED_CLASS_MAJOR];ALL_TAC] THEN
  SUBGOAL_THEN
   `st_mem S(c_unionTagged(st_core S)tag i v)
     (source_classUnion S(LENGTH(source_readClasses rd))data levels params member)`
   ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FITTED_CLASS_UNION_MEM];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`LENGTH(source_readClasses rd)`;
    `data:num->source_lfp_datum`;`levels:num->kname->num`;
    `params:num->num->V`;`member:num->num`;`c_unionTagged(st_core S)tag i v`]
    SOURCE_CLASS_UNION_VALUES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num`(X_CHOOSE_THEN `indices:V list`
    (X_CHOOSE_THEN `x:V` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL[`st_core S`;`tag:num`;`d:num`;`i:V`;
    `source_classPoint S data levels member d indices`;`v:V`;`x:V`]
    SOURCE_UNION_TAGGED_INJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM SET_THEORY];ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `d=tag` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `x:V=v` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN
   `source_spineFit S cval env phi rho(source_recursorFields g fvs major)
     (APPEND prefix(APPEND indices[v]))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`slot:num`;`fvs:kexpr list`;
      `major:kexpr`;`ty:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;
      `env:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`;`indices:V list`;
      `D:source_lfp_datum`;`m:num`;`cv:constant_val`;`caps:ind_caps`;`v:V`]
      SOURCE_STORED_RECURSOR_INPUT_RETURN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CLASS_CARRIER;SOURCE_CLASS_POINT];
      DISCH_TAC THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN
   `LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\ LENGTH(indices:V list)=LENGTH(fvs:kexpr list)`
   STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `LENGTH(prefix:V list)=LENGTH(source_genPrefix g)` ASSUME_TAC THENL
     [MP_TAC(SPECL[`source_readFields 0(source_genPrefix g)`;`S:st_ops`;
        `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`]
        SOURCE_SPINE_FIT_LENGTH) THEN ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL[`source_recursorFields g fvs major`;`S:st_ops`;
      `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
      `APPEND prefix(APPEND indices[v])`]SOURCE_SPINE_FIT_LENGTH) THEN
    ASM_REWRITE_TAC[SOURCE_RECURSOR_FIELDS;SOURCE_READ_FIELDS_LENGTH;LENGTH_APPEND;LENGTH_MAP;LENGTH] THEN
    ARITH_TAC;ALL_TAC] THEN
  EXISTS_TAC `indices:V list` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `blocks:source_lfp_datum list`;`phi:kname->num`;`rho:num->V`;`g:source_class_gen`;
    `rd:source_class_read`;`c:num`;`fvs:kexpr list`;`major:kexpr`;
    `prefix:V list`;`indices:V list`;`v:V`]SOURCE_GRAPH_RECURSOR_VALUE_APP) THEN
  ASM_REWRITE_TAC[]);;

let source_fitted_tag_recursor_representative_theorems=[
 "SOURCE_FITTED_TAG_RECURSOR_REPRESENTATIVE",SOURCE_FITTED_TAG_RECURSOR_REPRESENTATIVE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED TAG RECURSOR REPRESENTATIVE VERIFIED] %s\n%!" name)
 source_fitted_tag_recursor_representative_theorems;;
