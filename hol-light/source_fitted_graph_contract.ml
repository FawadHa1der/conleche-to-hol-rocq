(* Library contract for the concrete graph used by the generated value.
   The fifth actual predecessor-induction clause is not proved here. *)
open Con_leche;;
open Set_model_graphrec;;
open Source_graph_recursor_value;;
let SOURCE_FITTED_GRAPH_KIT = new_definition
 `source_fittedGraphKit S cval env blocks phi rho g rd prefix <=>
   let data=source_storedClassData blocks g rd in
   let levels=source_storedClassLevels blocks g rd phi in
   let params=source_storedClassParams S cval env phi rho prefix g rd in
   let member=source_storedClassMember blocks g rd in
   let point=source_classPoint S data levels member in
   c_graphRecKit(st_core S)(Level_eval phi(source_genElim g))
    (source_fittedClassUnion S(LENGTH(source_readClasses rd))data levels params member)
    (source_classDecoded S(LENGTH(source_readClasses rd))data levels params member)
    (source_fittedClassPredecessors S(LENGTH(source_readClasses rd))data levels params member
      (source_generatedCall S cval env phi point rho(source_callData g rd)prefix))
    (source_generatedBound S data member g rd prefix)
    (source_generatedStep S cval env phi point rho g rd prefix)`;;
let SOURCE_FITTED_GRAPH_AT_MEMBER = prove
 (`!S cval env blocks phi rho g rd prefix z.
   let data=source_storedClassData blocks g rd in
   let levels=source_storedClassLevels blocks g rd phi in
   let params=source_storedClassParams S cval env phi rho prefix g rd in
   let member=source_storedClassMember blocks g rd in
   let point=source_classPoint S data levels member in
   let domain=source_fittedClassUnion S(LENGTH(source_readClasses rd))data levels params member in
   let decode=source_classDecoded S(LENGTH(source_readClasses rd))data levels params member in
   let pred=source_fittedClassPredecessors S(LENGTH(source_readClasses rd))data levels params member
     (source_generatedCall S cval env phi point rho(source_callData g rd)prefix) in
   let bound=source_generatedBound S data member g rd prefix in
   let step=source_generatedStep S cval env phi point rho g rd prefix in
   SetTheory S /\ source_fittedGraphKit S cval env blocks phi rho g rd prefix /\ st_mem S z domain ==>
   st_mem S(source_fittedGraphAt S cval env blocks phi rho g rd prefix z)(bound z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_FITTED_GRAPH_KIT;SOURCE_FITTED_GRAPH_AT;st_mem;SET_THEORY] THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN MATCH_MP_TAC C_GKIT_REC_MEM_BOUND THEN ASM_REWRITE_TAC[]);;
let SOURCE_FITTED_GRAPH_AT_FUNCTION = prove
 (`!S cval env blocks phi rho g rd prefix.
   source_fittedGraphAt S cval env blocks phi rho g rd prefix=
   let data=source_storedClassData blocks g rd in
   let levels=source_storedClassLevels blocks g rd phi in
   let params=source_storedClassParams S cval env phi rho prefix g rd in
   let member=source_storedClassMember blocks g rd in
   let point=source_classPoint S data levels member in
   c_recAt(st_core S)(Level_eval phi(source_genElim g))
    (source_fittedClassUnion S(LENGTH(source_readClasses rd))data levels params member)
    (source_classDecoded S(LENGTH(source_readClasses rd))data levels params member)
    (source_fittedClassPredecessors S(LENGTH(source_readClasses rd))data levels params member
      (source_generatedCall S cval env phi point rho(source_callData g rd)prefix))
    (source_generatedBound S data member g rd prefix)
    (source_generatedStep S cval env phi point rho g rd prefix)`,
  REWRITE_TAC[FUN_EQ_THM;SOURCE_FITTED_GRAPH_AT;LET_DEF;LET_END_DEF]);;
let SOURCE_FITTED_GRAPH_AT_EQUATION = prove
 (`!S cval env blocks phi rho g rd prefix z e.
   let data=source_storedClassData blocks g rd in
   let levels=source_storedClassLevels blocks g rd phi in
   let params=source_storedClassParams S cval env phi rho prefix g rd in
   let member=source_storedClassMember blocks g rd in
   let point=source_classPoint S data levels member in
   let domain=source_fittedClassUnion S(LENGTH(source_readClasses rd))data levels params member in
   let decode=source_classDecoded S(LENGTH(source_readClasses rd))data levels params member in
   let pred=source_fittedClassPredecessors S(LENGTH(source_readClasses rd))data levels params member
     (source_generatedCall S cval env phi point rho(source_callData g rd)prefix) in
   let bound=source_generatedBound S data member g rd prefix in
   let step=source_generatedStep S cval env phi point rho g rd prefix in
   SetTheory S /\ source_fittedGraphKit S cval env blocks phi rho g rd prefix /\ st_mem S z domain /\ decode z e ==>
   source_fittedGraphAt S cval env blocks phi rho g rd prefix z=
    step e(c_graph(st_core S)(source_fittedGraphAt S cval env blocks phi rho g rd prefix)(pred e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_FITTED_GRAPH_KIT;SOURCE_FITTED_GRAPH_AT_FUNCTION;SOURCE_FITTED_GRAPH_AT;st_mem;SET_THEORY] THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN MATCH_MP_TAC C_GKIT_REC_EQ THEN ASM_REWRITE_TAC[]);;
let source_fitted_graph_contract_theorems=[
 "SOURCE_FITTED_GRAPH_AT_MEMBER",SOURCE_FITTED_GRAPH_AT_MEMBER;
 "SOURCE_FITTED_GRAPH_AT_FUNCTION",SOURCE_FITTED_GRAPH_AT_FUNCTION;
 "SOURCE_FITTED_GRAPH_AT_EQUATION",SOURCE_FITTED_GRAPH_AT_EQUATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED GRAPH CONTRACT VERIFIED] %s\n%!" name)source_fitted_graph_contract_theorems;;
