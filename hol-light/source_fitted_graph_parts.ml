(* Express the sequential graph IH law in the concrete ihParts coordinates
   produced by accepted rule generation and caller typing. *)
open Con_leche;;
open Source_fitted_graph_spine;;
let SOURCE_FITTED_GRAPH_IH_PARTS = prove
 (`!S count data levels params member cval env phi tup rho prefix fields graph out bound step
     g rd c j x fvs rest ws ihs.
   SetTheory S /\ source_callCtor g rd c j=x /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,rest) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
   source_optionMapM(source_ihType g x(LENGTH(source_genPrefix g))fvs ws)
     (list_of_seq(\i. i)(LENGTH(source_ihRows x)))=SOME ihs /\
   (!u. st_mem S u(source_fittedClassUnion S count data levels params member) ==> st_mem S(bound u)(st_typeU S out)) /\
   source_fittedCallGraphArgs S count data levels params member cval env phi tup rho(source_callData g rd)prefix out bound step c j fields graph /\
   (!l. l<LENGTH(source_ihRows x) ==> source_callRowReady g x fvs ws l) /\
   (!l prior vs indices args.
    let q=source_getDefault(source_ihRows x)l(0,(0,0)) in
    let d=LENGTH(source_genPrefix g)+source_ctorNumFields x in
    let base=source_consValues fields(source_consValues prefix rho) in
    let target=source_consValues args base in
    l<LENGTH(source_ihRows x) /\ source_spineFit S cval env phi base(source_take l(source_readFields d ihs))prior /\
    source_ihParts g(FST(SND q))(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))d=SOME(vs,indices) /\
    source_spineFit S cval env phi base(source_readFields d(MAP source_fvarTypeD vs))args ==>
    st_mem S(source_callTarget S cval env phi tup rho(source_callRow g rd x fvs ws q)prefix fields args)
      (source_fittedClassUnion S count data levels params member) /\
    bound(source_callTarget S cval env phi tup rho(source_callRow g rd x fvs ws q)prefix fields args)=
     spine_apps S(interp S cval env(source_readAt d(source_motVar g(FST(SND q))))phi(source_consValues(APPEND prefix fields)rho))
      (APPEND(MAP(\e. interp S cval env(source_readAt(d+LENGTH vs)e)phi target)indices)
       [interp S cval env(source_readAt(d+LENGTH vs)(mkAppN(source_getDefault fvs(FST q)(EBVar 0))vs))phi target])) ==>
   source_spineFit S cval env phi(source_consValues(APPEND prefix fields)rho)
    (source_readFields(LENGTH(source_genPrefix g)+source_ctorNumFields x)ihs)
    (source_generatedIHValues S cval env phi tup rho prefix fields graph g rd c j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_FITTED_GRAPH_IH_SPINE)))SOURCE_FITTED_GRAPH_IH_SPINE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_callRowReady g x fvs ws l` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?vs indices. source_ihParts g(FST(SND(source_getDefault(source_ihRows x)l(0,(0,0)))))
    (SND(SND(source_getDefault(source_ihRows x)l(0,(0,0)))))
    (source_getDefault ws(FST(source_getDefault(source_ihRows x)l(0,(0,0))))(EBVar 0))
    (LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,indices)`
    (X_CHOOSE_THEN `vs:kexpr list`(X_CHOOSE_THEN `indices:kexpr list` ASSUME_TAC)) THENL
   [MP_TAC(REWRITE_RULE[SOURCE_CALL_ROW_READY;LET_DEF;LET_END_DEF](ASSUME `source_callRowReady g x fvs ws l`)) THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_getDefault(source_ihRows x)l(0,(0,0))=EL l(source_ihRows x)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_GET_DEFAULT];ALL_TAC] THEN
  (fun goal->let eq=ASSUME `source_getDefault(source_ihRows x)l(0,(0,0))=EL l(source_ihRows x)` in
   (RULE_ASSUM_TAC(REWRITE_RULE[eq;SOURCE_CONS_VALUES_APPEND]) THEN ASSUME_TAC eq)goal) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `args:V list` THEN
  ASM_REWRITE_TAC[SOURCE_CALL_ROW;LET_DEF;LET_END_DEF;FST;SND;SOURCE_CONS_VALUES_APPEND] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`l:num`;
    `source_take l(MAP(source_callHypothesis S cval env phi tup rho prefix fields graph)
      (MAP(source_callRow g rd x fvs ws)(source_ihRows x)))`;
    `vs:kexpr list`;`indices:kexpr list`;`args:V list`]) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_CONS_VALUES_APPEND];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_CALL_ROW;LET_DEF;LET_END_DEF;FST;SND;SOURCE_CALL_VALUATION;
    SOURCE_CONS_VALUES_APPEND;GSYM MAP_o;o_DEF]);;
let source_fitted_graph_parts_theorems=["SOURCE_FITTED_GRAPH_IH_PARTS",SOURCE_FITTED_GRAPH_IH_PARTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED GRAPH PARTS VERIFIED] %s\n%!" name)source_fitted_graph_parts_theorems;;
