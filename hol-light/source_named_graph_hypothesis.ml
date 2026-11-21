(* A newly assigned graph recursor interprets the actual named recursive
   lambda. Its domains and argument readings remain in the old constructor
   model; assignment lookup and callee input fit are explicit interfaces. *)
open Con_leche;;
open Source_named_call_retained;;
let SOURCE_NAMED_GRAPH_HYPOTHESIS = prove
 (`!S cval env next out blocks phi rho g rd prefix fields q name us c fvs major.
   let point=source_classPoint S(source_storedClassData blocks g rd)(source_storedClassLevels blocks g rd phi)
     (source_storedClassMember blocks g rd) in
   SetTheory S /\ source_retainedNames cval env next out /\
   ALL(source_constsResolve env)(FST(SND(q:num#kexpr list#kexpr list#kexpr))) /\
   ALL(source_constsResolve env)(FST(SND(SND q))) /\ source_constsResolve env(SND(SND(SND q))) /\
   LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\
   LENGTH(FST(SND(SND q)))=LENGTH(fvs:kexpr list) /\ FST q=source_callRecursor rd c /\
   interp S next out(EConst name us)phi rho=source_graphRecursorValue S cval env blocks phi rho g rd c fvs major /\
   (!args. source_spineFit S cval env phi(source_consValues(APPEND prefix fields)rho)(FST(SND q))args ==>
    source_spineFit S cval env phi rho(source_recursorFields g fvs major)
     (APPEND prefix(APPEND
       (MAP(\e. interp S cval env e phi(source_callValuation rho prefix fields args))(FST(SND(SND q))))
       [interp S cval env(SND(SND(SND q)))phi(source_callValuation rho prefix fields args)]))) ==>
   source_namedCallHypothesis S next out phi rho prefix fields q name us=
   source_holeFamily S cval env phi(source_consValues(APPEND prefix fields)rho)(FST(SND q))
    (\args. source_fittedGraphAt S cval env blocks phi rho g rd prefix
      (source_callTarget S cval env phi point rho q prefix fields args))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_NAMED_CALL_RETAINED] THEN MATCH_MP_TAC SOURCE_HOLE_FAMILY_CONGR THEN
  X_GEN_TAC `args:V list` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_SIMP_TAC[SOURCE_GRAPH_RECURSOR_VALUE_APP;LENGTH_MAP;SOURCE_CALL_TARGET]);;
let source_named_graph_hypothesis_theorems=["SOURCE_NAMED_GRAPH_HYPOTHESIS",SOURCE_NAMED_GRAPH_HYPOTHESIS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NAMED GRAPH HYPOTHESIS VERIFIED] %s\n%!" name)source_named_graph_hypothesis_theorems;;
