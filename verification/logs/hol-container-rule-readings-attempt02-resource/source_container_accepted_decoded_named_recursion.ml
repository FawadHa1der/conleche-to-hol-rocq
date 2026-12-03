(* Actual accepted metadata and checked signatures discharge every
   semantic input of a sequential named recursive lambda. Earlier IH fit
   remains the ordinary sequential premise supplied by the graph spine. *)
open Con_leche;;
open Source_container_accepted_decoded_named_inputs;;
open Source_checked_minor_named_recursion;;
open Source_rule_ih_values;;
open Source_container_accepted_decoded_call;;
open Source_container_accepted_decoded_fields;;
open Source_context;;
open Source_generated_callee_selection;;
let SOURCE_CONTAINER_ACCEPTED_DECODED_NAMED_RECURSION = prove
 (`!S priorval priorBlocks cval env blocks current mode fe p isRec q tys g k j u xs phi rho prefix stream gens rhs
     ty fvs res ws ihs l prior vs indices omega levels nested params tbl ms cvs block rows envR find.
   let x=source_callCtor g(source_passReading q)k j in
   let row=source_getDefault(source_ihRows x)l(0,(0,0)) in
   let t=FST(SND row) in
   let d=LENGTH(source_genPrefix g)+source_ctorNumFields x in
   let call=source_callRow g(source_passReading q)x fvs ws row in
   let point=source_classPoint S(source_storedClassData blocks g(source_passReading q))
    (source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassMember blocks g(source_passReading q)) in
   phi=Level_substFn omega(source_recCommonLps(source_passShape q))levels /\ rho=(\i. st_empty S) /\
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpPositiveIndexCoverage blocks /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_classRecTysOk(source_core mode)env g(source_blockK(source_passShape q))(source_bs_recs(source_passShape q))stream(source_readClasses(source_passReading q))=INR gens /\
   source_genNumParams g=source_bs_nP(source_passShape q) /\
   st_mem S u(source_fittedClassUnion S(LENGTH(source_readClasses(source_passReading q)))(source_storedClassData blocks g(source_passReading q))
    (source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassParams S cval env phi rho prefix g(source_passReading q))
    (source_storedClassMember blocks g(source_passReading q))) /\
   env=source_consBlockCtors (source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_core mode)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_classesNfs(source_core mode)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_classesCtors(source_core mode)env(source_passShape q)tys(source_passReading q)(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_classDecoded S(LENGTH(source_readClasses(source_passReading q)))(source_storedClassData blocks g(source_passReading q))
    (source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassParams S cval env phi rho prefix g(source_passReading q))
    (source_storedClassMember blocks g(source_passReading q))u(k,(j,xs)) /\
   source_generationReady g /\ source_genSlots g=source_readSlots(source_passReading q) /\
   source_goodFields S cval env phi rho(source_readFields 0(source_genPrefix g)) /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   source_classGenRule g (source_classRecOf(source_readClasses(source_passReading q))gens)(MAP LParam(source_recCommonLps(source_passShape q)))(source_callClass(source_passReading q)k)
    (source_callCtor g(source_passReading q)k j)=SOME rhs /\
   source_minorTy g(source_callClass(source_passReading q)k)x(LENGTH(source_genPrefix g))=SOME ty /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\ l<LENGTH(source_ihRows x) /\
   source_ihParts g t(SND(SND row))(source_getDefault ws(FST row)(EBVar 0))
    (LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,indices) /\
   source_optionMapM(source_ihType g x(LENGTH(source_genPrefix g))fvs ws)
    (list_of_seq(\i. i)(LENGTH(source_ihRows x)))=SOME ihs /\
   source_spineFit S cval env phi(source_consValues xs(source_consValues prefix rho))
    (source_take l(source_readFields d ihs))prior /\
   source_genRecCheck(source_core mode)env(source_passShape q)nested params tbl(source_passReading q)ms cvs block=INR rows /\
   source_classRecsRulesOk(source_core mode)env envR g(source_classRecOf(source_readClasses(source_passReading q))gens)
    gens(source_readClasses(source_passReading q))=INR rows ==>
   source_namedCallHypothesis S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)
    (source_consBlockRecsT find(source_passShape q)0 rows env)phi rho prefix xs call
    (source_ruleCalleeName(source_classRecOf(source_readClasses(source_passReading q))gens)t)
    (MAP LParam(source_recCommonLps(source_passShape q)))=
   source_holeFamily S cval env phi(source_consValues(APPEND prefix xs)rho)(FST(SND call))
    (\args. source_fittedGraphAt S cval env blocks phi rho g(source_passReading q)prefix
      (source_callTarget S cval env phi point rho call prefix xs args))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`source_blockK(source_passShape q)`,`recK:num`;
      `MAP LParam(source_recCommonLps(source_passShape q))`,`us:klevel list`])
    (fst(strip_forall(concl SOURCE_CONTAINER_ACCEPTED_DECODED_CALL))))SOURCE_CONTAINER_ACCEPTED_DECODED_CALL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ty0:kexpr`(X_CHOOSE_THEN `fvs0:kexpr list`(X_CHOOSE_THEN `res0:kexpr`
    (X_CHOOSE_THEN `ws0:kexpr list`(X_CHOOSE_THEN `ihs0:kexpr list` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `(ty0:kexpr)=ty` SUBST_ALL_TAC THENL
   [POP_ASSUM_LIST(fun ths->MAP_EVERY MP_TAC(List.filter(fun th->
      try let _,r=dest_eq(concl th) in aconv r `SOME(ty0:kexpr)` || aconv r `SOME(ty:kexpr)`
      with Failure _->false)ths)) THEN MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `(fvs0:kexpr list,res0:kexpr)=(fvs,res)` (fun th->MAP_EVERY SUBST_ALL_TAC(CONJUNCTS(REWRITE_RULE[PAIR_EQ]th))) THENL
   [POP_ASSUM_LIST(fun ths->MAP_EVERY MP_TAC(List.filter(fun th->
      try let _,r=dest_eq(concl th) in aconv r `SOME(fvs0:kexpr list,res0:kexpr)` || aconv r `SOME(fvs:kexpr list,res:kexpr)`
      with Failure _->false)ths)) THEN MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `(ws0:kexpr list)=ws` SUBST_ALL_TAC THENL
   [POP_ASSUM_LIST(fun ths->MAP_EVERY MP_TAC(List.filter(fun th->
      try let _,r=dest_eq(concl th) in aconv r `SOME(ws0:kexpr list)` || aconv r `SOME(ws:kexpr list)`
      with Failure _->false)ths)) THEN MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `(ihs0:kexpr list)=ihs` SUBST_ALL_TAC THENL
   [POP_ASSUM_LIST(fun ths->MAP_EVERY MP_TAC(List.filter(fun th->
      try let _,r=dest_eq(concl th) in aconv r `SOME(ihs0:kexpr list)` || aconv r `SOME(ihs:kexpr list)`
      with Failure _->false)ths)) THEN MESON_TAC[injectivity "option"];ALL_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`source_bs_nP(source_passShape q)`,`np:num`;`res:kexpr`,`result:kexpr`])
    (fst(strip_forall(concl SOURCE_CONTAINER_ACCEPTED_DECODED_FIELD_FIT))))SOURCE_CONTAINER_ACCEPTED_DECODED_FIELD_FIT) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`source_blockK(source_passShape q)`,`recK:num`;
      `MAP LParam(source_recCommonLps(source_passShape q))`,`us:klevel list`])
    (fst(strip_forall(concl SOURCE_CONTAINER_ACCEPTED_DECODED_NAMED_INPUTS))))SOURCE_CONTAINER_ACCEPTED_DECODED_NAMED_INPUTS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `s:num`(X_CHOOSE_THEN `ifvs:kexpr list`(X_CHOOSE_THEN `major:kexpr`
      (X_CHOOSE_THEN `name:kname` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `LENGTH(gens:constant_val list)=LENGTH(source_readClasses(source_passReading q))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PASS_GENERATED_RECURSOR_COUNT];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange(source_ordinaryConclusion g(source_callClass(source_passReading q)k)
    (source_callCtor g(source_passReading q)k j)fvs res)<=
    LENGTH(source_genPrefix g)+source_ctorNumFields(source_callCtor g(source_passReading q)k j)+LENGTH(ihs:kexpr list)` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `LENGTH(source_genPrefix g)+source_ctorNumFields(source_callCtor g(source_passReading q)k j)` THEN
    ASM_REWRITE_TAC[LE_ADD_LCANCEL;LE_ADD];ALL_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`source_callClass(source_passReading q)k`,`c:num`;
    `source_callCtor g(source_passReading q)k j`,`x:source_class_ctor`;`xs:V list`,`fields:V list`;
    `source_passReading q`,`rd:source_class_read`;`source_core mode`,`r:source_calls`;
    `source_passShape q`,`p:source_block_shape`;`stream:constant_val list`,`incoming:constant_val list`;`levels:klevel list`,`us:klevel list`])
    (fst(strip_forall(concl SOURCE_CHECKED_MINOR_NAMED_RECURSION))))SOURCE_CHECKED_MINOR_NAMED_RECURSION) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `phi=Level_substFn omega(source_recCommonLps(source_passShape q))levels`)] THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `rho=(\i:num. st_empty S)`)] THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[GSYM ADD_ASSOC;SOURCE_GRADEDTY]) THEN ASM_REWRITE_TAC[GSYM ADD_ASSOC] THEN ASM_MESON_TAC[];
    DISCH_THEN(fun th->FIRST_X_ASSUM(fun lookup->
      let lhs,_=dest_eq(concl lookup) in let head,_=strip_comb lhs in
      if fst(dest_const head)="source_classRecOf" then
        REWRITE_TAC[SOURCE_RULE_CALLEE_NAME;lookup] THEN MATCH_ACCEPT_TAC th
      else failwith "actual callee lookup"))]);;
let source_container_accepted_decoded_named_recursion_theorems=["SOURCE_CONTAINER_ACCEPTED_DECODED_NAMED_RECURSION",SOURCE_CONTAINER_ACCEPTED_DECODED_NAMED_RECURSION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED DECODED NAMED RECURSION VERIFIED] %s\n%!" name)source_container_accepted_decoded_named_recursion_theorems;;
