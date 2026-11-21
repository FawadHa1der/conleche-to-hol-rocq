(* A graph argument on the actual generated predecessors supplies values
   in every generated call domain. Landing and motive interpretation stay
   explicit until supplied by the stored-field and class-bound proofs. *)
open Con_leche;;
open Source_generated_call_values;;
open Source_fitted_call_values;;
open Source_call_domain_reading;;
let SOURCE_FITTED_CALL_GRAPH_ARGS = new_definition
 `source_fittedCallGraphArgs S count data levels params member cval env phi tup rho ihd prefix out bound step c j fields graph <=>
   st_mem S graph(c_piSet(st_core S)
    (source_fittedClassPredecessors S count data levels params member
     (source_generatedCall S cval env phi tup rho(ihd:num->num->(num#kexpr list#kexpr list#kexpr)list)prefix)((c:num),((j:num),(fields:V list))))
    (\u. st_app S(c_gGraph(st_core S)out(source_fittedClassUnion S count data levels params member)
      (source_classDecoded S count data levels params member)
      (source_fittedClassPredecessors S count data levels params member
       (source_generatedCall S cval env phi tup rho ihd prefix))bound step)u))`;;
let SOURCE_FITTED_CALL_DOMAIN_MEMBER = prove
 (`!S count data levels params member cval env phi tup rho ihd prefix c j fields q out bound step graph motive.
   SetTheory S /\ MEM q(ihd c j) /\
   (!args. source_spineFit S cval env phi(source_consValues(APPEND prefix fields)rho)(FST(SND q))args ==>
     st_mem S(source_callTarget S cval env phi tup rho(q:num#kexpr list#kexpr list#kexpr)prefix fields args)
       (source_fittedClassUnion S count data levels params member) /\
     bound(source_callTarget S cval env phi tup rho q prefix fields args)=
      spine_apps S motive(APPEND(MAP(\e. interp S cval env e phi(source_callValuation rho prefix fields args))(FST(SND(SND q))))
       [interp S cval env(SND(SND(SND q)))phi(source_callValuation rho prefix fields args)])) /\
   (!u. st_mem S u(source_fittedClassUnion S count data levels params member) ==> st_mem S(bound u)(st_typeU S out)) /\
   source_fittedCallGraphArgs S count data levels params member cval env phi tup rho ihd prefix out bound step c j fields graph ==>
   st_mem S(source_callHypothesis S cval env phi tup rho prefix fields graph q)
    (source_callDomain S cval env phi motive q(source_consValues(APPEND prefix fields)rho))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FITTED_CALL_GRAPH_ARGS] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_CALL_HYPOTHESIS;SOURCE_CALL_DOMAIN] THEN
  MATCH_MP_TAC SOURCE_HOLE_FAMILY_MEMBER THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN X_GEN_TAC `args:V list` THEN DISCH_TAC THEN BETA_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `args:V list`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`count:num`;`data:num->source_lfp_datum`;`levels:num->kname->num`;`params:num->num->V`;
      `member:num->num`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`tup:num->V list->V`;`rho:num->V`;
      `ihd:num->num->(num#kexpr list#kexpr list#kexpr)list`;`prefix:V list`;`c:num`;`j:num`;`fields:V list`;
      `q:num#kexpr list#kexpr list#kexpr`;`args:V list`;`out:num`;`bound:V->V`;`step:(num#num#V list)->V->V`;`graph:V`]
      SOURCE_FITTED_CALL_GRAPH_BOUND) THEN
    ASM_SIMP_TAC[SOURCE_CALL_HYPOTHESIS_APP] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CALL_VALUATION]) THEN ASM_REWRITE_TAC[SOURCE_CALL_VALUATION];
    SUBGOAL_THEN `st_IsTy S(bound(source_callTarget S cval env phi tup rho(q:num#kexpr list#kexpr list#kexpr)prefix fields args))` MP_TAC THENL
     [MATCH_MP_TAC ST_ISTY_OF_MEM_TYPEU THEN EXISTS_TAC `out:num` THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CALL_VALUATION]) THEN ASM_REWRITE_TAC[SOURCE_CALL_VALUATION]]]);;
let source_fitted_call_hypothesis_theorems=[
 "SOURCE_FITTED_CALL_DOMAIN_MEMBER",SOURCE_FITTED_CALL_DOMAIN_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED CALL HYPOTHESIS VERIFIED] %s\n%!" name)source_fitted_call_hypothesis_theorems;;
