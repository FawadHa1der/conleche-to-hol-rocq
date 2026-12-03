(* The actual sequential typed call uses the installed generated name.
   No separate assigned-value, universe-equality or callee-fit oracle is
   needed; the source-generated row and earlier IH fit supply them. *)
open Con_leche;;
open Source_selected_named_hypothesis;;
open Source_sequential_row_fit;;
open Source_call_row_resolution;;
let SOURCE_SEQUENTIAL_NAMED_RECURSION = prove
 (`!g c x ty fvs res ws ihs S cval env omega us prefix fields prior l vs indices s ifvs major rd
     blocks r p nested params tbl ms cvs block rows envR incoming gens name find.
   let phi=Level_substFn omega(source_recCommonLps p)us in
   let rho=(\i. st_empty S) in
   let q=source_getDefault(source_ihRows x)l(0,(0,0)) in
   let t=FST(SND q) in
   let d=LENGTH(source_genPrefix g)+source_ctorNumFields x in
   let base=source_consValues prefix rho in
   let call=source_callRow g rd x fvs ws q in
   let point=source_classPoint S(source_storedClassData blocks g rd)(source_storedClassLevels blocks g rd phi)
     (source_storedClassMember blocks g rd) in
   SetTheory S /\ EnvModel_pred S env cval /\ source_generationReady g /\
   source_goodFields S cval env phi rho(source_readFields 0(source_genPrefix g)) /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   source_minorTy g c x(LENGTH(source_genPrefix g))=SOME ty /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
   source_optionMapM(source_ihType g x(LENGTH(source_genPrefix g))fvs ws)
    (list_of_seq(\i. i)(LENGTH(source_ihRows x)))=SOME ihs /\
   source_rawFieldFrames(LENGTH(source_genPrefix g))(MAP source_eraseFVarTys(APPEND(MAP source_fvarTypeD fvs)ihs)) /\
   source_fvarRange(source_ordinaryConclusion g c x fvs res)<=d+LENGTH ihs /\
   source_bvarBound(source_ordinaryConclusion g c x fvs res)=0 /\
   GradedDenoted S cval env(source_readAt(LENGTH(source_genPrefix g))ty)phi base /\
   source_spineFit S cval env phi base(source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))fields /\
   l<LENGTH(source_ihRows x) /\ source_callRowReady g x fvs ws l /\
   source_spineFit S cval env phi(source_consValues fields base)(source_take l(source_readFields d ihs))prior /\
   source_ihParts g t(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))d=SOME(vs,indices) /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])t=SOME s /\
   source_genMajor g t(LENGTH(source_genPrefix g))=SOME(ifvs,major) /\
   LENGTH indices=source_majorNumIndices(source_getDefault(source_genClasses g)t source_defaultMajor) /\
   source_constsResolve env(source_getDefault ws(FST q)(EBVar 0)) /\
   source_constsResolve env(source_getDefault fvs(FST q)(EBVar 0)) /\
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR rows /\
   source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)incoming(source_readClasses rd)=INR gens /\
   source_classRecsRulesOk r env envR g(source_classRecOf(source_readClasses rd)gens)gens(source_readClasses rd)=INR rows /\
   LENGTH gens=LENGTH(source_readClasses rd) /\
   source_classRecOf(source_readClasses rd)gens t=SOME name ==>
   source_namedCallHypothesis S(source_graphRecReadings S cval env blocks g rd rows)
    (source_consBlockRecsT find p 0 rows env)phi rho prefix fields call name(MAP LParam(source_recCommonLps p))=
   source_holeFamily S cval env phi(source_consValues(APPEND prefix fields)rho)(FST(SND call))
    (\args. source_fittedGraphAt S cval env blocks phi rho g rd prefix
      (source_callTarget S cval env phi point rho call prefix fields args))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(prefix:V list)=LENGTH(source_genPrefix g)` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`source_readFields 0(source_genPrefix g)`;`S:st_ops`;`cval:kname->(kname->num)->V`;
     `env:kenv`;`Level_substFn omega(source_recCommonLps p)us`;`\i:num. st_empty S`;`prefix:V list`]
     SOURCE_SPINE_FIT_LENGTH) THEN ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`rd:source_class_read`;`x:source_class_ctor`;`fvs:kexpr list`;`ws:kexpr list`;
    `source_getDefault(source_ihRows x)l(0,(0,0))`;`vs:kexpr list`;`indices:kexpr list`;`env:kenv`]
    SOURCE_CALL_ROW_RESOLVED) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`rd:source_class_read`;`x:source_class_ctor`;`fvs:kexpr list`;`ws:kexpr list`;
    `source_getDefault(source_ihRows x)l(0,(0,0))`;`vs:kexpr list`;`indices:kexpr list`]SOURCE_CALL_ROW_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "row_parts") THEN
  MP_TAC(SPECL(List.map(vsubst[
     `FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`,`c:num`;
     `source_callRow g rd x fvs ws(source_getDefault(source_ihRows x)l(0,(0,0)))`,`q:num#kexpr list#kexpr list#kexpr`])
    (fst(strip_forall(concl SOURCE_SELECTED_NAMED_GRAPH_HYPOTHESIS))))SOURCE_SELECTED_NAMED_GRAPH_HYPOTHESIS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`ifs:kexpr list`;`maj:kexpr`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(ifs:kexpr list)=ifvs /\ (maj:kexpr)=major` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
     [ASM_MESON_TAC[injectivity "option";PAIR_EQ];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "row_parts"(fun th->REWRITE_TAC[th;FST;SND;LENGTH_MAP]) THEN MP_TAC(SPECL[`g:source_class_gen`;`FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;
       `LENGTH(source_genPrefix g)`;`ifvs:kexpr list`;`major:kexpr`]SOURCE_GEN_MAJOR_INDICES) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
    X_GEN_TAC `args:V list` THEN DISCH_TAC THEN
    MP_TAC(SPECL(List.map(vsubst[`Level_substFn omega(source_recCommonLps p)us`,`phi:kname->num`;
      `\i:num. st_empty S`,`rho:num->V`])
      (fst(strip_forall(concl SOURCE_SEQUENTIAL_ROW_RECURSOR_FIT))))SOURCE_SEQUENTIAL_ROW_RECURSOR_FIT) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "row_parts"(fun th->RULE_ASSUM_TAC(REWRITE_RULE[th;FST;SND;SOURCE_CONS_VALUES_APPEND])) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "row_parts"(fun th->REWRITE_TAC[th;FST;SND]) THEN
      MESON_TAC[]];
    DISCH_THEN MATCH_ACCEPT_TAC]);;
let source_sequential_named_recursion_theorems=["SOURCE_SEQUENTIAL_NAMED_RECURSION",SOURCE_SEQUENTIAL_NAMED_RECURSION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SEQUENTIAL NAMED RECURSION VERIFIED] %s\n%!" name)source_sequential_named_recursion_theorems;;
