(* Source-only draft: the five concrete clauses of the fitted graph kit.
   This is a definitional bridge, not a proof of any of the five laws.
   In particular, the core universe and application operations are
   normalized on both sides, as well as membership. *)
open Con_leche;;
open Set_model_graphrec;;
open Source_fitted_graph_contract;;
let SOURCE_FITTED_GRAPH_KIT_CLAUSES = prove
 (`!S cval env blocks phi rho g rd prefix.
   let count=LENGTH(source_readClasses rd) in
   let data=source_storedClassData blocks g rd in
   let levels=source_storedClassLevels blocks g rd phi in
   let params=source_storedClassParams S cval env phi rho prefix g rd in
   let member=source_storedClassMember blocks g rd in
   let point=source_classPoint S data levels member in
   let out=Level_eval phi(source_genElim g) in
   let domain=source_fittedClassUnion S count data levels params member in
   let decode=source_classDecoded S count data levels params member in
   let pred=source_fittedClassPredecessors S count data levels params member
     (source_generatedCall S cval env phi point rho(source_callData g rd)prefix) in
   let bound=source_generatedBound S data member g rd prefix in
   let step=source_generatedStep S cval env phi point rho g rd prefix in
   source_fittedGraphKit S cval env blocks phi rho g rd prefix <=>
   (!u e. st_mem S u domain /\ decode u e ==>
     c_subset(st_core S)(pred e)domain) /\
   (!u. st_mem S u domain ==> st_mem S(bound u)(st_typeU S out)) /\
   (!u e graph. st_mem S u domain /\ decode u e /\
     st_mem S graph(c_piSet(st_core S)(pred e)
       (\v. st_app S(c_gGraph(st_core S)out domain decode pred bound step)v)) ==>
     st_mem S(step e graph)(bound u)) /\
   (!u e f. st_mem S u domain /\ decode u e /\ decode u f ==>
     e=f \/ !v v'. st_mem S v(bound u) /\ st_mem S v'(bound u) ==> v=v') /\
   (!P. (!x. st_mem S x domain /\
      (?d. decode x d /\ !j. st_mem S j(pred d) ==> P j) ==> P x) ==>
     !x. st_mem S x domain ==> P x)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_FITTED_GRAPH_KIT;c_graphRecKit;
    st_mem;st_typeU;st_univ;st_app]);;
let source_fitted_graph_kit_clauses_theorems=[
 "SOURCE_FITTED_GRAPH_KIT_CLAUSES",SOURCE_FITTED_GRAPH_KIT_CLAUSES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then
 failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED GRAPH KIT CLAUSES VERIFIED] %s\n%!" name)
 source_fitted_graph_kit_clauses_theorems;;
