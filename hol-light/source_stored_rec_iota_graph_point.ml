(* Actual source dispatch evaluates at the exact selected runtime major,
   prefix and indices, with no separately supplied graph-point identity. *)
open Con_leche;;
open Source_stored_rec_iota_value;;
open Source_runtime_major_value;;
open Source_recursor_input_parts;;
let SOURCE_STORED_REC_IOTA_GRAPH_POINT = prove
 (`!S cval env blocks g rd r p nested params tbl ms cvs block rows envR incoming gens recOf j q phi rho us find
     mode calls d e result.
   let next=source_graphRecReadings S cval env blocks g rd rows in
   let out=source_consBlockRecsT find p 0 rows env in
   let prefix=MAP(\a. interp S next out(source_readAt d a)phi rho)(rule_take(source_rulePrefixAt p j)(getAppArgs e)) in
   let indices=MAP(\a. interp S next out(source_readAt d a)phi rho)
     (rule_drop(source_rulePrefixAt p j)(rule_take(source_majorIdxAt p j)(getAppArgs e))) in
   SetTheory S /\ source_generationReady g /\ source_genRecCheck r env p nested params tbl rd ms cvs block=INR rows /\
   source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)incoming(source_readClasses rd)=INR gens /\
   source_classRecsRulesOk r env envR g recOf gens(source_readClasses rd)=INR rows /\ source_nthOption rows j=SOME q /\
   getAppFn e=EConst(cv_name(FST q))us /\ source_runIota mode calls out d e=INR(SOME result) /\
   GradedDenoted S next out(source_readAt d e)phi rho /\ ~(interp S next out(source_readAt d e)phi rho=st_pt S) ==>
   ?c fvs major. source_nthOption(source_readClasses rd)j=SOME c /\ source_getDefault(source_readClasses rd)j 0=c /\
    MEM c(source_readClasses rd) /\ cv_lparams(FST q)=source_recCommonLps p /\
    source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
    source_classGenRecTy g c=SOME(cv_type(FST q)) /\
    source_rulePrefixAt p j=LENGTH(source_genPrefix g) /\
    source_majorIdxAt p j=LENGTH(source_genPrefix g)+LENGTH fvs /\
    source_spineFit S cval env(Level_substFn phi(source_recCommonLps p)us)(\i. st_empty S)
      (source_recursorFields g fvs major)(MAP(\a. interp S next out(source_readAt d a)phi rho)(getAppArgs e)) /\
    interp S next out(source_readAt d e)phi rho=
     source_fittedGraphAt S cval env blocks(Level_substFn phi(source_recCommonLps p)us)(\i. st_empty S)g rd prefix
      (c_unionTagged(st_core S)(source_callRecursor rd c)
       (source_classPoint S(source_storedClassData blocks g rd)
        (source_storedClassLevels blocks g rd(Level_substFn phi(source_recCommonLps p)us))
        (source_storedClassMember blocks g rd)(source_callRecursor rd c)indices)
       (interp S next out(source_readAt d(source_nth(source_majorIdxAt p j)(getAppArgs e)))phi rho))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_STORED_REC_IOTA_VALUE)))SOURCE_STORED_REC_IOTA_VALUE) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `major:kexpr` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL(List.map(vsubst[
    `Level_substFn phi(source_recCommonLps p)us`,`phi:kname->num`;`\i:num. st_empty S`,`rho:num->V`;
    `MAP(\a. interp S(source_graphRecReadings S cval env blocks g rd rows)(source_consBlockRecsT find p 0 rows env)
      (source_readAt d a)phi rho)(getAppArgs e)`,`values:V list`])
    (fst(strip_forall(concl SOURCE_RECURSOR_INPUT_PARTS))))SOURCE_RECURSOR_INPUT_PARTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `prefix:V list`(X_CHOOSE_THEN `indices:V list`(X_CHOOSE_THEN `v:V` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL[`getAppArgs e`;`\a. interp S(source_graphRecReadings S cval env blocks g rd rows)
      (source_consBlockRecsT find p 0 rows env)(source_readAt d a)phi rho`;
    `prefix:V list`;`indices:V list`;`v:V`;`source_rulePrefixAt p j`;`LENGTH(fvs:kexpr list)`]SOURCE_RULE_INPUT_SLICES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL[`getAppArgs e`;`\a. interp S(source_graphRecReadings S cval env blocks g rd rows)
      (source_consBlockRecsT find p 0 rows env)(source_readAt d a)phi rho`;
    `prefix:V list`;`indices:V list`;`v:V`;`source_majorIdxAt p j`]SOURCE_RULE_INPUT_MAJOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];BETA_TAC THEN DISCH_THEN(fun th->ASSUME_TAC th THEN
    ASSUME_TAC(REWRITE_RULE[ASSUME `source_majorIdxAt p j=LENGTH(source_genPrefix g)+LENGTH(fvs:kexpr list)`]th))] THEN
  SUBGOAL_THEN `source_majorIdxAt p j=source_rulePrefixAt p j+LENGTH(fvs:kexpr list)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`c:num`;`fvs:kexpr list`;`major:kexpr`] THEN
  EVERY(List.init 9(fun _->CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC])) THEN
  REWRITE_TAC[ASSUME `source_majorIdxAt p j=source_rulePrefixAt p j+LENGTH(fvs:kexpr list)`] THEN
  SUBGOAL_THEN `MAP(\a. interp S(source_graphRecReadings S cval env blocks g rd rows)(source_consBlockRecsT find p 0 rows env)
      (source_readAt d a)phi rho)(rule_take(source_rulePrefixAt p j)(getAppArgs e))=prefix /\
    MAP(\a. interp S(source_graphRecReadings S cval env blocks g rd rows)(source_consBlockRecsT find p 0 rows env)
      (source_readAt d a)phi rho)(rule_drop(source_rulePrefixAt p j)
      (rule_take(source_rulePrefixAt p j+LENGTH(fvs:kexpr list))(getAppArgs e)))=indices`
    (fun th->REWRITE_TAC[th]) THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  UNDISCH_TAC `interp S(source_graphRecReadings S cval env blocks g rd rows)(source_consBlockRecsT find p 0 rows env)
    (source_readAt d e)phi rho=source_graphRecursorLeaf S cval env blocks(Level_substFn phi(source_recCommonLps p)us)
    (\i. st_empty S)g rd c fvs
     (MAP(\a. interp S(source_graphRecReadings S cval env blocks g rd rows)(source_consBlockRecsT find p 0 rows env)
       (source_readAt d a)phi rho)(getAppArgs e))` THEN
  ASM_SIMP_TAC[SOURCE_GRAPH_RECURSOR_LEAF;SOURCE_RECURSOR_ARGUMENT_PARTS_SPLIT;LET_DEF;LET_END_DEF;FST;SND]);;
let source_stored_rec_iota_graph_point_theorems=["SOURCE_STORED_REC_IOTA_GRAPH_POINT",SOURCE_STORED_REC_IOTA_GRAPH_POINT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED REC IOTA GRAPH POINT VERIFIED] %s\n%!" name)source_stored_rec_iota_graph_point_theorems;;
