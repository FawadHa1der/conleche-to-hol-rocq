(* The concrete recursor restriction is the typed predecessor graph used
   by the already checked sequential generated-IH proof. *)
open Con_leche;;
open Set_model_graphrec;;
open Source_fitted_graph_contract;;
open Source_fitted_call_hypothesis;;
let SOURCE_FITTED_GRAPH_ARGUMENTS = new_definition
 `source_fittedGraphArguments S cval env blocks phi rho g rd prefix e=
   let data=source_storedClassData blocks g rd in
   let levels=source_storedClassLevels blocks g rd phi in
   let params=source_storedClassParams S cval env phi rho prefix g rd in
   let member=source_storedClassMember blocks g rd in
   let point=source_classPoint S data levels member in
   c_graph(st_core S)(source_fittedGraphAt S cval env blocks phi rho g rd prefix)
    (source_fittedClassPredecessors S(LENGTH(source_readClasses rd))data levels params member
      (source_generatedCall S cval env phi point rho(source_callData g rd)prefix)e)`;;
let SOURCE_FITTED_GRAPH_ARGUMENTS_TYPED = prove
 (`!S cval env blocks phi rho g rd prefix z c j fields.
   let data=source_storedClassData blocks g rd in
   let levels=source_storedClassLevels blocks g rd phi in
   let params=source_storedClassParams S cval env phi rho prefix g rd in
   let member=source_storedClassMember blocks g rd in
   let point=source_classPoint S data levels member in
   SetTheory S /\ source_fittedGraphKit S cval env blocks phi rho g rd prefix /\
   st_mem S z(source_fittedClassUnion S(LENGTH(source_readClasses rd))data levels params member) /\
   source_classDecoded S(LENGTH(source_readClasses rd))data levels params member z(c,(j,fields)) ==>
   source_fittedCallGraphArgs S(LENGTH(source_readClasses rd))data levels params member cval env phi point rho
    (source_callData g rd)prefix(Level_eval phi(source_genElim g))(source_generatedBound S data member g rd prefix)
    (source_generatedStep S cval env phi point rho g rd prefix)c j fields
    (source_fittedGraphArguments S cval env blocks phi rho g rd prefix(c,(j,fields)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_FITTED_GRAPH_KIT;
    SOURCE_FITTED_GRAPH_ARGUMENTS;SOURCE_FITTED_CALL_GRAPH_ARGS;SOURCE_FITTED_GRAPH_AT_FUNCTION;
    st_mem;st_app;SET_THEORY] THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MATCH_MP_TAC C_GKIT_RECGRAPH_MEM_PISET THEN EXISTS_TAC `z:V` THEN ASM_REWRITE_TAC[]);;
let source_fitted_graph_arguments_theorems=["SOURCE_FITTED_GRAPH_ARGUMENTS_TYPED",SOURCE_FITTED_GRAPH_ARGUMENTS_TYPED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED GRAPH ARGUMENTS VERIFIED] %s\n%!" name)source_fitted_graph_arguments_theorems;;
