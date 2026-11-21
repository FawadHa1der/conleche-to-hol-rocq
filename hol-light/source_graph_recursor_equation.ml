(* Computation for the concrete curried graph recursor.  This is the
   conditional graph-kit interface; actual predecessor induction is
   established separately from the executed positivity forest. *)
open Con_leche;;
open Set_theory_core;;
open Source_graph_recursor_value;;
open Source_fitted_graph_contract;;
open Source_fitted_call_values;;
let SOURCE_GRAPH_RECURSOR_EQUATION = prove
 (`!S cval env blocks phi rho g rd c fvs major prefix indices v j fields.
   let data=source_storedClassData blocks g rd in
   let levels=source_storedClassLevels blocks g rd phi in
   let params=source_storedClassParams S cval env phi rho prefix g rd in
   let member=source_storedClassMember blocks g rd in
   let point=source_classPoint S data levels member in
   let tag=source_callRecursor rd c in
   let z=c_unionTagged(st_core S)tag(point tag indices)v in
   let pred=source_fittedClassPredecessors S(LENGTH(source_readClasses rd))data levels params member
     (source_generatedCall S cval env phi point rho(source_callData g rd)prefix) in
   let graph=c_graph(st_core S)(source_fittedGraphAt S cval env blocks phi rho g rd prefix)(pred(tag,(j,fields))) in
   SetTheory S /\ LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\ LENGTH(indices:V list)=LENGTH(fvs:kexpr list) /\
   source_spineFit S cval env phi rho(source_recursorFields g fvs major)(APPEND prefix(APPEND indices[v])) /\
   source_fittedGraphKit S cval env blocks phi rho g rd prefix /\
   st_mem S z(source_fittedClassUnion S(LENGTH(source_readClasses rd))data levels params member) /\
   source_classDecoded S(LENGTH(source_readClasses rd))data levels params member z(tag,(j,fields)) ==>
   spine_apps S(source_graphRecursorValue S cval env blocks phi rho g rd c fvs major)(APPEND prefix(APPEND indices[v]))=
   spine_apps S(source_generatedMinorValue S g rd prefix tag j)
    (APPEND fields(source_generatedIHValues S cval env phi point rho prefix fields graph g rd tag j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_GRAPH_RECURSOR_VALUE_APP] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;
    `phi:kname->num`;`rho:num->V`;`g:source_class_gen`;`rd:source_class_read`;`prefix:V list`;
    `c_unionTagged(st_core S)(source_callRecursor rd c)
      (source_classPoint S(source_storedClassData blocks g rd)(source_storedClassLevels blocks g rd phi)
       (source_storedClassMember blocks g rd)(source_callRecursor rd c)indices)v`;
    `(source_callRecursor rd c,((j:num),(fields:V list)))`]SOURCE_FITTED_GRAPH_AT_EQUATION) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_GENERATED_STEP;FST;SND]);;
let SOURCE_GRAPH_CALL_HYPOTHESIS_APP = prove
 (`!S cval env blocks phi rho g rd prefix c j fields q args.
   let data=source_storedClassData blocks g rd in
   let levels=source_storedClassLevels blocks g rd phi in
   let params=source_storedClassParams S cval env phi rho prefix g rd in
   let member=source_storedClassMember blocks g rd in
   let point=source_classPoint S data levels member in
   let target=source_callTarget S cval env phi point rho(q:num#kexpr list#kexpr list#kexpr)prefix fields args in
   let pred=source_fittedClassPredecessors S(LENGTH(source_readClasses rd))data levels params member
     (source_generatedCall S cval env phi point rho(source_callData g rd)prefix) in
   let graph=c_graph(st_core S)(source_fittedGraphAt S cval env blocks phi rho g rd prefix)(pred(c,(j,fields))) in
   SetTheory S /\ MEM q(source_callData g rd c j) /\
   source_spineFit S cval env phi(source_consValues(APPEND prefix fields)rho)(FST(SND q))args /\
   st_mem S target(source_fittedClassUnion S(LENGTH(source_readClasses rd))data levels params member) ==>
   spine_apps S(source_callHypothesis S cval env phi point rho prefix fields graph q)args=
   source_fittedGraphAt S cval env blocks phi rho g rd prefix target`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_CALL_HYPOTHESIS_APP] THEN REWRITE_TAC[st_app] THEN
  MATCH_MP_TAC C_APP_GRAPH THEN REWRITE_TAC[GSYM SET_THEORY;GSYM st_mem] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FITTED_CALL_PREDECESSOR THEN ASM_REWRITE_TAC[]);;
let source_graph_recursor_equation_theorems=[
 "SOURCE_GRAPH_RECURSOR_EQUATION",SOURCE_GRAPH_RECURSOR_EQUATION;
 "SOURCE_GRAPH_CALL_HYPOTHESIS_APP",SOURCE_GRAPH_CALL_HYPOTHESIS_APP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GRAPH RECURSOR EQUATION VERIFIED] %s\n%!" name)source_graph_recursor_equation_theorems;;
