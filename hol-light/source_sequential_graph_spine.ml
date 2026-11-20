(* The actual predecessor graph constructs IHs sequentially. Later calls may use the already constructed and fitted IH prefix. *)
open Con_leche;;
open Source_sequential_ih_spine;;
open Source_call_hypothesis_typing;;
let SOURCE_SEQUENTIAL_GRAPH_IH_SPINE = prove
 (`!S count data levels params member cval env phi tup rho prefix fields graph out bound step
     g rd c j x fvs rest ws ihs.
   SetTheory S /\ source_callCtor g rd c j=x /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,rest) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
   source_optionMapM(source_ihType g x(LENGTH(source_genPrefix g))fvs ws)
     (list_of_seq(\i. i)(LENGTH(source_ihRows x)))=SOME ihs /\
   (!u. st_mem S u(source_classUnion S count data levels params member) ==> st_mem S(bound u)(st_typeU S out)) /\
   source_callGraphArgs S count data levels params member cval env phi tup rho(source_callData g rd)prefix out bound step c j fields graph /\
   (!l. l<LENGTH(source_ihRows x) /\
    source_spineFit S cval env phi(source_consValues(APPEND prefix fields)rho)
     (source_take l(source_readFields(LENGTH(source_genPrefix g)+source_ctorNumFields x)ihs))
     (source_take l(MAP(source_callHypothesis S cval env phi tup rho prefix fields graph)
       (MAP(source_callRow g rd x fvs ws)(source_ihRows x)))) ==> source_callRowReady g x fvs ws l /\
    !args. source_spineFit S cval env phi(source_consValues(APPEND prefix fields)rho)
      (FST(SND(source_callRow g rd x fvs ws(EL l(source_ihRows x)))))args ==>
     st_mem S(source_callTarget S cval env phi tup rho(source_callRow g rd x fvs ws(EL l(source_ihRows x)))prefix fields args)
      (source_classUnion S count data levels params member) /\
     bound(source_callTarget S cval env phi tup rho(source_callRow g rd x fvs ws(EL l(source_ihRows x)))prefix fields args)=
      spine_apps S
       (interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x)
        (source_motVar g(FST(SND(EL l(source_ihRows x))))))phi(source_consValues(APPEND prefix fields)rho))
       (APPEND(MAP(\e. interp S cval env e phi(source_callValuation rho prefix fields args))
         (FST(SND(SND(source_callRow g rd x fvs ws(EL l(source_ihRows x)))))))
        [interp S cval env(SND(SND(SND(source_callRow g rd x fvs ws(EL l(source_ihRows x))))))phi
          (source_callValuation rho prefix fields args)])) ==>
   source_spineFit S cval env phi(source_consValues(APPEND prefix fields)rho)
    (source_readFields(LENGTH(source_genPrefix g)+source_ctorNumFields x)ihs)
    (source_generatedIHValues S cval env phi tup rho prefix fields graph g rd c j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`rd:source_class_read`;`c:num`;`j:num`;`x:source_class_ctor`;
    `fvs:kexpr list`;`rest:kexpr`;`ws:kexpr list`;`ihs:kexpr list`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`tup:num->V list->V`;`rho:num->V`;
    `prefix:V list`;`fields:V list`;`graph:V`]SOURCE_SEQUENTIAL_GENERATED_IH_SPINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`count:num`;`data:num->source_lfp_datum`;`levels:num->kname->num`;`params:num->num->V`;
    `member:num->num`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`tup:num->V list->V`;`rho:num->V`;
    `source_callData g rd`;`prefix:V list`;`c:num`;`j:num`;`fields:V list`;
    `source_callRow g rd x fvs ws(EL l(source_ihRows x))`;`out:num`;`bound:V->V`;`step:(num#num#V list)->V->V`;`graph:V`;
    `interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x)
      (source_motVar g(FST(SND(EL l(source_ihRows x))))))phi(source_consValues(APPEND prefix fields)rho)`]
    SOURCE_GENERATED_CALL_DOMAIN_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `source_callData g rd c j=MAP(source_callRow g rd x fvs ws)(source_ihRows x)` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_CALL_DATA_ROWS THEN EXISTS_TAC `rest:kexpr` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `EL l(source_ihRows x)` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[MEM_EL]);;
let source_sequential_graph_spine_theorems=["SOURCE_SEQUENTIAL_GRAPH_IH_SPINE",SOURCE_SEQUENTIAL_GRAPH_IH_SPINE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SEQUENTIAL GRAPH SPINE VERIFIED] %s\n%!" name)source_sequential_graph_spine_theorems;;
