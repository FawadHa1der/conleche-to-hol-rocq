(* Every fitted graph-domain element has its exact class/index/payload
   witnesses. Proof-valued payloads do not erase either tagged coordinate. *)
open Con_leche;;
open Source_checked_class_carrier;;
open Source_fitted_class_union;;
open Source_class_union;;
open Source_union_rec;;
let SOURCE_FITTED_CLASS_TAGGED_CASES = prove
 (`!S count data levels params member u.
   SetTheory S /\ st_mem S u(source_fittedClassUnion S count data levels params member) ==>
   ?c idx y. u=c_unionTagged(st_core S)c idx y /\ c<count /\
    source_lfpParamSat S(data c)(levels c)(params c) /\
    st_mem S idx(source_classIndexSpace S data levels params member c) /\
    st_mem S y(st_app S(source_classCarrier S data levels params member c)idx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S u(source_classUnion S count data levels params member)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`count:num`;`data:num->source_lfp_datum`;`levels:num->kname->num`;
     `params:num->num->V`;`member:num->num`;`u:V`]SOURCE_FITTED_CLASS_UNION_MEM) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
     DISCH_THEN(fun th->MP_TAC(MATCH_MP(fst(EQ_IMP_RULE th))
      (ASSUME `st_mem S u(source_fittedClassUnion S count data levels params member)`))) THEN
     SIMP_TAC[]];ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[SOURCE_CLASS_UNION;st_mem]
   (ASSUME `st_mem S u(source_classUnion S count data levels params member)`)) THEN
  SIMP_TAC[ASSUME `SetTheory S`;SOURCE_UNION_SET_MEMBER;GSYM SET_THEORY;GSYM st_mem;GSYM st_app] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `idx:V`(X_CHOOSE_THEN `y:V` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`S:st_ops`;`count:num`;`data:num->source_lfp_datum`;`levels:num->kname->num`;
   `params:num->num->V`;`member:num->num`;`c:num`;`idx:V`;`y:V`]SOURCE_FITTED_CLASS_TAG_PARTS) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[GSYM(ASSUME `u=c_unionTagged(st_core S)c idx y`)] THEN FIRST_ASSUM ACCEPT_TAC];STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC[`c:num`;`idx:V`;`y:V`] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_fitted_class_tagged_cases_theorems=["SOURCE_FITTED_CLASS_TAGGED_CASES",SOURCE_FITTED_CLASS_TAGGED_CASES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED CLASS TAGGED CASES VERIFIED] %s\n%!" name)source_fitted_class_tagged_cases_theorems;;
