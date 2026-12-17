(* Predecessor induction supplies a decoding. Every decoding at this tag gives the selected minor with its actual hypotheses. Uncompiled source draft. *)
open Con_leche;;
open Checker_foundation;;
open Set_model_graphrec;;
open Source_class_graph;;
open Source_generated_step;;
open Source_fitted_graph_contract;;

let SOURCE_ANYFUEL_GRAPH_KIT_DECODED = prove
 (`!C level u dec pred bound step.
   c_graphRecKit (C:A set_core) level u (dec:A->R->bool) pred bound step ==>
   !x. c_mem C x u ==> ?d. dec x d`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`C:A set_core`;`level:num`;`u:A`;`dec:A->R->bool`;
    `pred:R->A`;`bound:A->A`;`step:R->A->A`;`\x:A. ?d:R. dec x d`]C_GKIT_INDUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN X_GEN_TAC `x:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
      (X_CHOOSE_THEN `d:R` (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
    EXISTS_TAC `d:R` THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN ACCEPT_TAC]);;

let SOURCE_ANYFUEL_FITTED_GRAPH_TAG_RESULT = prove
 (`!S cval env blocks phi rho g rd prefix tag i v result.
   let z=c_unionTagged(st_core S)tag i v in
   let data=source_storedClassData blocks g rd in
   let levels=source_storedClassLevels blocks g rd phi in
   let params=source_storedClassParams S cval env phi rho prefix g rd in
   let member=source_storedClassMember blocks g rd in
   let point=source_classPoint S data levels member in
   let domain=source_fittedClassUnion S(LENGTH(source_readClasses rd))data levels params member in
   let decode=source_classDecoded S(LENGTH(source_readClasses rd))data levels params member in
   let pred=source_fittedClassPredecessors S(LENGTH(source_readClasses rd))data levels params member
     (source_generatedCall S cval env phi point rho(source_callData g rd)prefix) in
   let graph=c_graph(st_core S)(source_fittedGraphAt S cval env blocks phi rho g rd prefix) in
   SetTheory S /\ source_fittedGraphKit S cval env blocks phi rho g rd prefix /\
   st_mem S z domain /\ result=source_fittedGraphAt S cval env blocks phi rho g rd prefix z ==>
   st_mem S result(source_generatedBound S data member g rd prefix z) /\
   (?k fields. decode z(tag,(k,fields))) /\
   (!k fields. decode z(tag,(k,fields)) ==>
    result=spine_apps S(source_generatedMinorValue S g rd prefix tag k)
      (APPEND fields(source_generatedIHValues S cval env phi point rho prefix fields
        (graph(pred(tag,(k,fields))))g rd tag k)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fitted_kit")
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;
    `cval:kname->(kname->num)->V`;
    `env:kenv`;
    `blocks:source_lfp_datum list`;
    `phi:kname->num`;
    `rho:num->V`;
    `g:source_class_gen`;
    `rd:source_class_read`;
    `prefix:V list`;
    `c_unionTagged(st_core S)tag i v`]SOURCE_FITTED_GRAPH_AT_MEMBER) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];
    USE_THEN "fitted_kit" (fun th -> MP_TAC(MATCH_MP SOURCE_ANYFUEL_GRAPH_KIT_DECODED
      (REWRITE_RULE[SOURCE_FITTED_GRAPH_KIT;LET_DEF;LET_END_DEF]th))) THEN
    DISCH_THEN(MP_TAC o SPEC `c_unionTagged(st_core S)tag i v`) THEN
    ANTS_TAC THENL [REWRITE_TAC[GSYM st_mem] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num`(X_CHOOSE_THEN `k:num`
      (X_CHOOSE_THEN `fields:V list` (LABEL_TAC "decoded")))) THEN
    SUBGOAL_THEN `(d:num)=tag` SUBST_ALL_TAC THENL
     [REMOVE_THEN "decoded" MP_TAC THEN ASM_SIMP_TAC[SOURCE_CLASS_DECODED_TAG] THEN
      DISCH_THEN(fun th -> ACCEPT_TAC(SYM(CONJUNCT1 th)));
      MAP_EVERY EXISTS_TAC[`k:num`;`fields:V list`] THEN FIRST_ASSUM ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC[`k:num`;`fields:V list`] THEN DISCH_TAC THEN
    MP_TAC(SPECL[`S:st_ops`;
    `cval:kname->(kname->num)->V`;
    `env:kenv`;
    `blocks:source_lfp_datum list`;
    `phi:kname->num`;
    `rho:num->V`;
    `g:source_class_gen`;
    `rd:source_class_read`;
    `prefix:V list`;
    `c_unionTagged(st_core S)tag i v`;
    `((tag:num),((k:num),(fields:V list)))`]SOURCE_FITTED_GRAPH_AT_EQUATION) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_GENERATED_STEP;FST;SND] THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]]);;

let source_anyfuel_fitted_graph_realized_theorems=[
 "SOURCE_ANYFUEL_GRAPH_KIT_DECODED",SOURCE_ANYFUEL_GRAPH_KIT_DECODED;
 "SOURCE_ANYFUEL_FITTED_GRAPH_TAG_RESULT",SOURCE_ANYFUEL_FITTED_GRAPH_TAG_RESULT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL FITTED GRAPH REALIZED VERIFIED] %s\n%!" name)source_anyfuel_fitted_graph_realized_theorems;;
