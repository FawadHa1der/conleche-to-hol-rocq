(* The recursor value is the actual generated telescope curried around
   the concrete fitted graph. Prefixes, indices and major are extracted
   from the supplied argument list, without an assumed case function. *)
open Con_leche;;
open Source_recursor_value;;
open Source_fitted_class_graph;;
open Source_generated_stored_maps;;
open Source_generated_bound;;
open Source_generated_step;;
let SOURCE_TAKE_APPEND_PREFIX = prove
 (`!xs:A list. !ys. source_take(LENGTH xs)(APPEND xs ys)=xs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH;APPEND;SOURCE_TAKE_ZERO;SOURCE_TAKE;NOT_SUC;SUC_SUB1]);;
let SOURCE_DROP_APPEND_PREFIX = prove
 (`!xs:A list. !ys. source_drop(LENGTH xs)(APPEND xs ys)=ys`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH;APPEND;SOURCE_DROP_ZERO;SOURCE_DROP;NOT_SUC;SUC_SUB1]);;
let SOURCE_RECURSOR_ARGUMENT_PARTS = new_definition
 `source_recursorArgumentParts g fvs (values:V list)=
   (source_take(LENGTH(source_genPrefix g))values,
    (source_take(LENGTH(fvs:kexpr list))(source_drop(LENGTH(source_genPrefix g))values),
     HD(source_drop(LENGTH fvs)(source_drop(LENGTH(source_genPrefix g))values))))`;;
let SOURCE_RECURSOR_ARGUMENT_PARTS_SPLIT = prove
 (`!g fvs prefix indices v. LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\ LENGTH(indices:V list)=LENGTH(fvs:kexpr list) ==>
   source_recursorArgumentParts g fvs(APPEND prefix(APPEND indices[v]))=(prefix,(indices,v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RECURSOR_ARGUMENT_PARTS] THEN
  REWRITE_TAC[GSYM(ASSUME `LENGTH(prefix:V list)=LENGTH(source_genPrefix g)`);
    GSYM(ASSUME `LENGTH(indices:V list)=LENGTH(fvs:kexpr list)`);
    SOURCE_TAKE_APPEND_PREFIX;SOURCE_DROP_APPEND_PREFIX;HD]);;
let SOURCE_FITTED_GRAPH_AT = new_definition
 `source_fittedGraphAt S cval env blocks phi rho g rd prefix z=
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
    (source_generatedStep S cval env phi point rho g rd prefix)z`;;
let SOURCE_GRAPH_RECURSOR_LEAF = new_definition
 `source_graphRecursorLeaf S cval env blocks phi rho g rd c fvs values=
   let parts=source_recursorArgumentParts g fvs values in
   let tag=source_callRecursor rd c in
   source_fittedGraphAt S cval env blocks phi rho g rd(FST parts)
    (c_unionTagged(st_core S)tag
      (source_classPoint S(source_storedClassData blocks g rd)(source_storedClassLevels blocks g rd phi)
       (source_storedClassMember blocks g rd)tag(FST(SND parts)))
      (SND(SND parts)))`;;
let SOURCE_GRAPH_RECURSOR_VALUE = new_definition
 `source_graphRecursorValue S cval env blocks phi rho g rd c fvs major=
   source_recursorValue S cval env phi rho g fvs major
    (source_graphRecursorLeaf S cval env blocks phi rho g rd c fvs)`;;
let SOURCE_GRAPH_RECURSOR_VALUE_APP = prove
 (`!S cval env blocks phi rho g rd c fvs major prefix indices v.
   SetTheory S /\ LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\ LENGTH(indices:V list)=LENGTH(fvs:kexpr list) /\
   source_spineFit S cval env phi rho(source_recursorFields g fvs major)(APPEND prefix(APPEND indices[v])) ==>
   spine_apps S(source_graphRecursorValue S cval env blocks phi rho g rd c fvs major)(APPEND prefix(APPEND indices[v]))=
   source_fittedGraphAt S cval env blocks phi rho g rd prefix
    (c_unionTagged(st_core S)(source_callRecursor rd c)
      (source_classPoint S(source_storedClassData blocks g rd)(source_storedClassLevels blocks g rd phi)
       (source_storedClassMember blocks g rd)(source_callRecursor rd c)indices)v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_GRAPH_RECURSOR_VALUE] THEN
  ASM_SIMP_TAC[SOURCE_RECURSOR_VALUE_APP;SOURCE_GRAPH_RECURSOR_LEAF;SOURCE_RECURSOR_ARGUMENT_PARTS_SPLIT;
    LET_DEF;LET_END_DEF;FST;SND]);;
let source_graph_recursor_value_theorems=[
 "SOURCE_TAKE_APPEND_PREFIX",SOURCE_TAKE_APPEND_PREFIX;
 "SOURCE_DROP_APPEND_PREFIX",SOURCE_DROP_APPEND_PREFIX;
 "SOURCE_RECURSOR_ARGUMENT_PARTS_SPLIT",SOURCE_RECURSOR_ARGUMENT_PARTS_SPLIT;
 "SOURCE_GRAPH_RECURSOR_VALUE_APP",SOURCE_GRAPH_RECURSOR_VALUE_APP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GRAPH RECURSOR VALUE VERIFIED] %s\n%!" name)source_graph_recursor_value_theorems;;
