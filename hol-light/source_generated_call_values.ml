(* Values of the generated induction hypotheses at an actual graph
   argument. The graph's own predecessor fibre supplies every call. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Set_model_graphrec;;
open Source_generated_call_data;;
open Source_class_graph;;
open Source_hole_values;;
let SOURCE_CALL_HYPOTHESIS = new_definition
 `source_callHypothesis S cval env phi tup rho prefix fields graph q=
   source_holeFamily S cval env phi(source_consValues(APPEND prefix fields)rho)(FST(SND q))
    (\args. st_app S graph(source_callTarget S cval env phi tup rho(q:num#kexpr list#kexpr list#kexpr) prefix fields args))`;;
let SOURCE_CALL_HYPOTHESIS_APP = prove
 (`!S cval env phi tup rho prefix fields graph q args. SetTheory S /\
   source_spineFit S cval env phi(source_consValues(APPEND prefix fields)rho)(FST(SND q))args ==>
   spine_apps S(source_callHypothesis S cval env phi tup rho prefix fields graph q)args=
    st_app S graph(source_callTarget S cval env phi tup rho(q:num#kexpr list#kexpr list#kexpr) prefix fields args)`,
  SIMP_TAC[SOURCE_CALL_HYPOTHESIS;SOURCE_HOLE_FAMILY_APP]);;
let SOURCE_GENERATED_CALL_PREDECESSOR = prove
 (`!S count data levels params member cval env phi tup rho ihd prefix c j fields q args.
   SetTheory S /\ MEM q(ihd c j) /\
   source_spineFit S cval env phi(source_consValues(APPEND prefix fields)rho)(FST(SND q))args /\
   st_mem S(source_callTarget S cval env phi tup rho(q:num#kexpr list#kexpr list#kexpr) prefix fields args)
    (source_classUnion S count data levels params member) ==>
   st_mem S(source_callTarget S cval env phi tup rho(q:num#kexpr list#kexpr list#kexpr) prefix fields args)
    (source_classPredecessors S count data levels params member
     (source_generatedCall S cval env phi tup rho(ihd:num->num->(num#kexpr list#kexpr list#kexpr)list)prefix)((c:num),((j:num),(fields:V list))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_CLASS_PREDECESSORS_MEMBER;FST;SND] THEN
  REWRITE_TAC[SOURCE_GENERATED_CALL] THEN MAP_EVERY EXISTS_TAC
   [`q:num#kexpr list#kexpr list#kexpr`;`args:V list`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_GENERATED_CALL_GRAPH_BOUND = prove
 (`!S count data levels params member cval env phi tup rho ihd prefix c j fields q args out bound step graph.
   SetTheory S /\ MEM q(ihd c j) /\
   source_spineFit S cval env phi(source_consValues(APPEND prefix fields)rho)(FST(SND q))args /\
   st_mem S(source_callTarget S cval env phi tup rho(q:num#kexpr list#kexpr list#kexpr) prefix fields args)
    (source_classUnion S count data levels params member) /\
   (!u. st_mem S u(source_classUnion S count data levels params member) ==> st_mem S(bound u)(st_typeU S out)) /\
   st_mem S graph(c_piSet(st_core S)
    (source_classPredecessors S count data levels params member
     (source_generatedCall S cval env phi tup rho(ihd:num->num->(num#kexpr list#kexpr list#kexpr)list)prefix)((c:num),((j:num),(fields:V list))))
    (\u. st_app S(c_gGraph(st_core S)out(source_classUnion S count data levels params member)
      (source_classDecoded S count data levels params member)
      (source_classPredecessors S count data levels params member
       (source_generatedCall S cval env phi tup rho(ihd:num->num->(num#kexpr list#kexpr list#kexpr)list)prefix))bound step)u)) ==>
   st_mem S(spine_apps S(source_callHypothesis S cval env phi tup rho prefix fields graph q)args)
    (bound(source_callTarget S cval env phi tup rho(q:num#kexpr list#kexpr list#kexpr) prefix fields args))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_CALL_HYPOTHESIS_APP] THEN
  SUBGOAL_THEN `st_mem S(source_callTarget S cval env phi tup rho(q:num#kexpr list#kexpr list#kexpr) prefix fields args)
    (source_classPredecessors S count data levels params member
     (source_generatedCall S cval env phi tup rho(ihd:num->num->(num#kexpr list#kexpr list#kexpr)list)prefix)((c:num),((j:num),(fields:V list))))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GENERATED_CALL_PREDECESSOR THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(ISPECL[`st_core S`;`out:num`;`source_classUnion S count data levels params member`;
    `source_classDecoded S count data levels params member`;
    `source_classPredecessors S count data levels params member(source_generatedCall S cval env phi tup rho(ihd:num->num->(num#kexpr list#kexpr list#kexpr)list)prefix)`;
    `bound:V->V`;`step:(num#num#V list)->V->V`;
    `source_callTarget S cval env phi tup rho(q:num#kexpr list#kexpr list#kexpr) prefix fields args`;
    `st_app S graph(source_callTarget S cval env phi tup rho(q:num#kexpr list#kexpr list#kexpr) prefix fields args)`]C_GGRAPH_MEM_BOUND) THEN
  REWRITE_TAC[GSYM st_mem;GSYM st_app;GSYM st_univ;GSYM st_typeU;GSYM SET_THEORY] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CLASS_PREDECESSORS_SUBSET THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL[`st_core S`;
       `source_classPredecessors S count data levels params member(source_generatedCall S cval env phi tup rho(ihd:num->num->(num#kexpr list#kexpr list#kexpr)list)prefix)((c:num),((j:num),(fields:V list)))`;
       `\u:V. st_app S(c_gGraph(st_core S)out(source_classUnion S count data levels params member)
         (source_classDecoded S count data levels params member)
         (source_classPredecessors S count data levels params member(source_generatedCall S cval env phi tup rho(ihd:num->num->(num#kexpr list#kexpr list#kexpr)list)prefix))bound step)u`;
       `graph:V`;`source_callTarget S cval env phi tup rho(q:num#kexpr list#kexpr list#kexpr) prefix fields args`]C_APP_MEM_PISET) THEN
      ASM_REWRITE_TAC[GSYM st_mem;GSYM st_app;GSYM SET_THEORY]];
    DISCH_TAC THEN ASM_REWRITE_TAC[]]);;
let source_generated_call_values_theorems=[
 "SOURCE_CALL_HYPOTHESIS_APP",SOURCE_CALL_HYPOTHESIS_APP;
 "SOURCE_GENERATED_CALL_PREDECESSOR",SOURCE_GENERATED_CALL_PREDECESSOR;
 "SOURCE_GENERATED_CALL_GRAPH_BOUND",SOURCE_GENERATED_CALL_GRAPH_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED CALL VALUES VERIFIED] %s\n%!" name)source_generated_call_values_theorems;;
