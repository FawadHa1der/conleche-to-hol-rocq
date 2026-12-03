(* The generated opening executes the same successful K.53 comparison.
   Relocated domains come from the two actual opening runs. *)
open Con_leche;;
open Source_k53_erasure_execution;;
open Source_k53_rename_execution;;
open Source_relocated_recursive_telescope;;
open Source_relocated_domains;;
open Source_target_k53_run;;
open Source_renamed_leaf;;
open Source_free_renaming;;
open Source_block_telescope;;
open Source_class_generate;;
open Source_class_fields;;
let SOURCE_GENERATED_K53_EXECUTION = prove
 (`!r env p tys mc n ty0 a xs tail generatedTy b ys result ty ds i k tele leaf field.
   source_openPisAtFvars n ty0 a=SOME(xs,tail) /\
   source_openPisAtFvars n generatedTy b=SOME(ys,result) /\
   source_fvarRange ty0<=a /\ source_fvarRange ty<=a /\ LENGTH(source_majorOpeners mc)<=a /\
   source_stripPis k(source_fvarTypeD(source_getDefault xs i(EBVar 0)))=SOME(tele,leaf) /\
   source_classLeafAt mc leaf /\ source_targetPiDomsWith xs ty=SOME ds /\ source_nthOption ds i=SOME field /\
   source_targetK53 r env p tys mc tele leaf field=INR T ==>
   ?ws teleR leafR es fieldR.
    source_targetPiDomsWith ys ty0=SOME ws /\
    source_stripPis k(source_getDefault ws i(EBVar 0))=SOME(teleR,leafR) /\
    source_classLeafAt mc leafR /\
    source_targetPiDomsWith ys ty=SOME es /\ source_nthOption es i=SOME fieldR /\
    source_targetK53 r env p tys mc teleR leafR fieldR=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i<n` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;SOURCE_TARGET_PI_DOMS_LENGTH;SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`n:num`;`ty0:kexpr`;`a:num`;`xs:kexpr list`;`tail:kexpr`;`generatedTy:kexpr`;`b:num`;
    `ys:kexpr list`;`result:kexpr`;`i:num`;`k:num`;`tele:kexpr list`;`leaf:kexpr`]
    SOURCE_RELOCATED_RECURSIVE_TELESCOPE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ws:kexpr list`(X_CHOOSE_THEN `teleR:kexpr list`(X_CHOOSE_THEN `leafR:kexpr` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`n:num`;`ty0:kexpr`;`a:num`;`xs:kexpr list`;`tail:kexpr`;`generatedTy:kexpr`;`b:num`;
    `ys:kexpr list`;`result:kexpr`;`ty:kexpr`;`ds:kexpr list`;`i:num`;`field:kexpr`]SOURCE_RELOCATED_FIELD_ENTRY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `es:kexpr list`(X_CHOOSE_THEN `fieldR:kexpr` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`mc:source_target_major`;
    `tele:kexpr list`;`leaf:kexpr`;`field:kexpr`;`a:num`;`b:num`]SOURCE_TARGET_K53_RENAMED_RUN) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `source_targetK53 r env p tys mc teleR leafR fieldR=INR T` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_TARGET_K53_ERASED_RUN THEN MAP_EVERY EXISTS_TAC
     [`MAP(source_renameFree(source_moveIndex a b))tele`;
      `source_renameFree(source_moveIndex a b)leaf`;`source_renameFree(source_moveIndex a b)field`] THEN
    ASM_REWRITE_TAC[GSYM MAP_o;o_DEF;SOURCE_RENAME_FREE_ERASE;ETA_AX];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`mc:source_target_major`;
    `tele:kexpr list`;`leaf:kexpr`;`field:kexpr`]SOURCE_TARGET_K53_RUN) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ds0:kexpr list`(X_CHOOSE_THEN `leaf0:kexpr`
    (X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `usW:klevel list`(X_CHOOSE_THEN `us:klevel list` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `name=source_majorInd mc` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `source_classLeafAt mc leaf` THEN ASM_REWRITE_TAC[SOURCE_CLASS_LEAF_AT];ALL_TAC] THEN
  MP_TAC(SPECL[`leaf:kexpr`;`leafR:kexpr`;`source_moveIndex a b`;`source_majorInd mc`;`us:klevel list`]
    SOURCE_RENAMED_LEAF_SHAPE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC[`ws:kexpr list`;`teleR:kexpr list`;`leafR:kexpr`;`es:kexpr list`;`fieldR:kexpr`] THEN
  ASM_REWRITE_TAC[SOURCE_CLASS_LEAF_AT]);;
let source_generated_k53_execution_theorems=["SOURCE_GENERATED_K53_EXECUTION",SOURCE_GENERATED_K53_EXECUTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED K53 EXECUTION VERIFIED] %s\n%!" name)source_generated_k53_execution_theorems;;
