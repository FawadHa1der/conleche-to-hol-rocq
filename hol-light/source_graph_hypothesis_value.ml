(* Equality of recursive hypotheses as values, including empty dependent
   argument domains. No extensionality premise about a recursor is used. *)
open Con_leche;;
open Set_theory_core;;
open Source_hole_values;;
open Source_graph_recursor_equation;;
let SOURCE_HOLE_FAMILY_CONGR = prove
 (`!fs S cval env phi rho f g.
   (!xs. source_spineFit S cval env phi rho fs xs ==> f xs=g xs) ==>
   source_holeFamily S cval env phi rho fs f=source_holeFamily S cval env phi rho fs g`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_HOLE_FAMILY] THEN MESON_TAC[SOURCE_SPINE_FIT_NIL];
    POP_ASSUM(LABEL_TAC "IH") THEN REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "leaf") THEN REWRITE_TAC[SOURCE_HOLE_FAMILY] THEN
    MATCH_MP_TAC ST_LAMV_CONGR THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN BETA_TAC THEN
    USE_THEN "IH" MATCH_MP_TAC THEN X_GEN_TAC `xs:V list` THEN DISCH_TAC THEN BETA_TAC THEN
    USE_THEN "leaf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[SOURCE_SPINE_FIT_CONS]]);;
let SOURCE_GRAPH_HYPOTHESIS_VALUE = prove
 (`!S cval env blocks phi rho g rd prefix c j fields q.
   let data=source_storedClassData blocks g rd in
   let levels=source_storedClassLevels blocks g rd phi in
   let params=source_storedClassParams S cval env phi rho prefix g rd in
   let member=source_storedClassMember blocks g rd in
   let point=source_classPoint S data levels member in
   let pred=source_fittedClassPredecessors S(LENGTH(source_readClasses rd))data levels params member
     (source_generatedCall S cval env phi point rho(source_callData g rd)prefix) in
   let graph=c_graph(st_core S)(source_fittedGraphAt S cval env blocks phi rho g rd prefix)(pred(c,(j,fields))) in
   SetTheory S /\ MEM q(source_callData g rd c j) /\
   (!args. source_spineFit S cval env phi(source_consValues(APPEND prefix fields)rho)(FST(SND q))args ==>
    st_mem S(source_callTarget S cval env phi point rho(q:num#kexpr list#kexpr list#kexpr)prefix fields args)
      (source_fittedClassUnion S(LENGTH(source_readClasses rd))data levels params member)) ==>
   source_callHypothesis S cval env phi point rho prefix fields graph q=
   source_holeFamily S cval env phi(source_consValues(APPEND prefix fields)rho)(FST(SND q))
     (\args. source_fittedGraphAt S cval env blocks phi rho g rd prefix
       (source_callTarget S cval env phi point rho q prefix fields args))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_CALL_HYPOTHESIS] THEN MATCH_MP_TAC SOURCE_HOLE_FAMILY_CONGR THEN
  X_GEN_TAC `args:V list` THEN DISCH_TAC THEN BETA_TAC THEN
  REWRITE_TAC[st_app] THEN MATCH_MP_TAC C_APP_GRAPH THEN
  REWRITE_TAC[GSYM SET_THEORY;GSYM st_mem] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_FITTED_CALL_PREDECESSOR THEN ASM_SIMP_TAC[]);;
let source_graph_hypothesis_value_theorems=[
 "SOURCE_HOLE_FAMILY_CONGR",SOURCE_HOLE_FAMILY_CONGR;
 "SOURCE_GRAPH_HYPOTHESIS_VALUE",SOURCE_GRAPH_HYPOTHESIS_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GRAPH HYPOTHESIS VALUE VERIFIED] %s\n%!" name)source_graph_hypothesis_value_theorems;;
