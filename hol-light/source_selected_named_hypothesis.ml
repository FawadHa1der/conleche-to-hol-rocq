(* Read the actual generated recursive head from the concrete final store.
   Its declared valuation is supplied by executed pins, not a value oracle. *)
open Con_leche;;
open Source_rec_projected_assignment;;
open Source_named_graph_hypothesis;;
let SOURCE_SELECTED_NAMED_GRAPH_HYPOTHESIS = prove
 (`!S cval env blocks g rd r p nested params tbl ms cvs block rows envR incoming gens c name find omega us prefix fields q.
   let phi=Level_substFn omega(source_recCommonLps p)us in
   let rho=(\i. st_empty S) in
   let next=source_graphRecReadings S cval env blocks g rd rows in
   let out=source_consBlockRecsT find p 0 rows env in
   let point=source_classPoint S(source_storedClassData blocks g rd)(source_storedClassLevels blocks g rd phi)
     (source_storedClassMember blocks g rd) in
   SetTheory S /\ source_genRecCheck r env p nested params tbl rd ms cvs block=INR rows /\
   source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)incoming(source_readClasses rd)=INR gens /\
   source_classRecsRulesOk r env envR g(source_classRecOf(source_readClasses rd)gens)gens(source_readClasses rd)=INR rows /\
   LENGTH gens=LENGTH(source_readClasses rd) /\ source_classRecOf(source_readClasses rd)gens c=SOME name /\
   ALL(source_constsResolve env)(FST(SND(q:num#kexpr list#kexpr list#kexpr))) /\
   ALL(source_constsResolve env)(FST(SND(SND q))) /\ source_constsResolve env(SND(SND(SND q))) /\
   LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\ FST q=source_callRecursor rd c /\
   (!fvs major. source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) ==>
    LENGTH(FST(SND(SND q)))=LENGTH(fvs:kexpr list) /\
    !args. source_spineFit S cval env phi(source_consValues(APPEND prefix fields)rho)(FST(SND q))args ==>
     source_spineFit S cval env phi rho(source_recursorFields g fvs major)
      (APPEND prefix(APPEND
        (MAP(\e. interp S cval env e phi(source_callValuation rho prefix fields args))(FST(SND(SND q))))
        [interp S cval env(SND(SND(SND q)))phi(source_callValuation rho prefix fields args)]))) ==>
   source_namedCallHypothesis S next out phi rho prefix fields q name(MAP LParam(source_recCommonLps p))=
   source_holeFamily S cval env phi(source_consValues(APPEND prefix fields)rho)(FST(SND q))
    (\args. source_fittedGraphAt S cval env blocks phi rho g rd prefix
      (source_callTarget S cval env phi point rho q prefix fields args))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;
    `g:source_class_gen`;`rd:source_class_read`;`r:source_calls`;`p:source_block_shape`;`nested:bool`;
    `params:kexpr list`;`tbl:source_nest_ctor_nf list`;`ms:source_target_major list`;`cvs:constant_val list`;
    `block:constant_info list`;`rows:(constant_val#source_target_major#kexpr list)list`;`envR:kenv`;
    `incoming:constant_val list`;`gens:constant_val list`;`c:num`;`name:kname`;
    `find:kname->constant_info option`;`omega:kname->num`;`\i:num. st_empty S`;`us:klevel list`]
    SOURCE_SELECTED_GRAPH_REC_PROJECTED) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `row:constant_val#source_target_major#kexpr list`
    (X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `major:kexpr` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `source_graphRecReadings S cval env blocks g rd rows`;`source_consBlockRecsT find p 0 rows env`;
    `blocks:source_lfp_datum list`;`Level_substFn omega(source_recCommonLps p)us`;`\i:num. st_empty S`;
    `g:source_class_gen`;`rd:source_class_read`;`prefix:V list`;`fields:V list`;
    `q:num#kexpr list#kexpr list#kexpr`;`name:kname`;`MAP LParam(source_recCommonLps p)`;
    `c:num`;`fvs:kexpr list`;`major:kexpr`](REWRITE_RULE[LET_DEF;LET_END_DEF]SOURCE_NAMED_GRAPH_HYPOTHESIS)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_ACCEPTED_GRAPH_RECS_RETAINED THEN
      MAP_EVERY EXISTS_TAC[`r:source_calls`;`nested:bool`;`params:kexpr list`;`tbl:source_nest_ctor_nf list`;
        `ms:source_target_major list`;`cvs:constant_val list`;`block:constant_info list`] THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[];
      ASM_MESON_TAC[]];
    DISCH_THEN MATCH_ACCEPT_TAC]);;
let source_selected_named_hypothesis_theorems=["SOURCE_SELECTED_NAMED_GRAPH_HYPOTHESIS",SOURCE_SELECTED_NAMED_GRAPH_HYPOTHESIS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SELECTED NAMED HYPOTHESIS VERIFIED] %s\n%!" name)source_selected_named_hypothesis_theorems;;
