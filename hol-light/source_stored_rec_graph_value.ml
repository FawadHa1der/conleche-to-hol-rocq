(* Every actual stored recursor row, including later rows for a repeated
   class, has its executed signature and exact concrete graph value. *)
open Con_leche;;
open Source_rec_common_levels;;
let SOURCE_STORED_GRAPH_REC_VALUE = prove
 (`!S cval env blocks g rd r p nested params tbl ms cvs block rows envR incoming gens recOf j q phi rho us.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR rows /\
   source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)incoming(source_readClasses rd)=INR gens /\
   source_classRecsRulesOk r env envR g recOf gens(source_readClasses rd)=INR rows /\ source_nthOption rows j=SOME q ==>
   ?c fvs major. source_nthOption(source_readClasses rd)j=SOME c /\ source_getDefault(source_readClasses rd)j 0=c /\
    MEM c(source_readClasses rd) /\ cv_lparams(FST q)=source_recCommonLps p /\
    source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
    source_classGenRecTy g c=SOME(cv_type(FST q)) /\
    !find. interp S(source_graphRecReadings S cval env blocks g rd rows)(source_consBlockRecsT find p 0 rows env)
      (EConst(cv_name(FST q))us)phi rho=
    source_graphRecursorValue S cval env blocks(Level_substFn phi(source_recCommonLps p)us)(\i. st_empty S)g rd c fvs major`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`source_blockK p`,`k:num`;`source_bs_recs p`,`rcs:source_rec_shape list`;
      `source_readClasses rd`,`classes:num list`])
    (fst(strip_forall(concl SOURCE_STORED_REC_GENERATED_SIGNATURE))))SOURCE_STORED_REC_GENERATED_SIGNATURE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `major:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `cv_lparams(FST(q:constant_val#source_target_major#kexpr list))=source_recCommonLps p` ASSUME_TAC THENL
   [MP_TAC(SPECL(fst(strip_forall(concl SOURCE_ACCEPTED_REC_COMMON_LPS)))SOURCE_ACCEPTED_REC_COMMON_LPS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN MATCH_ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `source_nameNodup(MAP(\q:constant_val#source_target_major#kexpr list. cv_name(FST q))rows)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GEN_REC_NAMES_NODUP THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`nested:bool`;`params:kexpr list`;
      `tbl:source_nest_ctor_nf list`;`rd:source_class_read`;`ms:source_target_major list`;`cvs:constant_val list`;
      `block:constant_info list`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`c:num`;`fvs:kexpr list`;`major:kexpr`] THEN
  EVERY(List.init 6(fun _->CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC])) THEN
  X_GEN_TAC `find:kname->constant_info option` THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_GRAPH_REC_INSTALLED_CONSTANT)))SOURCE_GRAPH_REC_INSTALLED_CONSTANT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[]]);;
let SOURCE_STORED_GRAPH_REC_APPLICATION = prove
 (`!S cval env blocks g rd r p nested params tbl ms cvs block rows envR incoming gens recOf j q phi rho us.
   SetTheory S /\ source_genRecCheck r env p nested params tbl rd ms cvs block=INR rows /\
   source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)incoming(source_readClasses rd)=INR gens /\
   source_classRecsRulesOk r env envR g recOf gens(source_readClasses rd)=INR rows /\ source_nthOption rows j=SOME q ==>
   ?c fvs major. source_nthOption(source_readClasses rd)j=SOME c /\ source_getDefault(source_readClasses rd)j 0=c /\
    MEM c(source_readClasses rd) /\ cv_lparams(FST q)=source_recCommonLps p /\
    source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
    source_classGenRecTy g c=SOME(cv_type(FST q)) /\
    !find prefix indices v.
     LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\ LENGTH(indices:V list)=LENGTH(fvs:kexpr list) /\
     source_spineFit S cval env(Level_substFn phi(source_recCommonLps p)us)(\i. st_empty S)
       (source_recursorFields g fvs major)(APPEND prefix(APPEND indices[v])) ==>
     spine_apps S(interp S(source_graphRecReadings S cval env blocks g rd rows)(source_consBlockRecsT find p 0 rows env)
       (EConst(cv_name(FST q))us)phi rho)(APPEND prefix(APPEND indices[v]))=
     source_fittedGraphAt S cval env blocks(Level_substFn phi(source_recCommonLps p)us)(\i. st_empty S)g rd prefix
      (c_unionTagged(st_core S)(source_callRecursor rd c)
       (source_classPoint S(source_storedClassData blocks g rd)
        (source_storedClassLevels blocks g rd(Level_substFn phi(source_recCommonLps p)us))
        (source_storedClassMember blocks g rd)(source_callRecursor rd c)indices)v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_STORED_GRAPH_REC_VALUE)))SOURCE_STORED_GRAPH_REC_VALUE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `major:kexpr` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC[`c:num`;`fvs:kexpr list`;`major:kexpr`] THEN
  EVERY(List.init 6(fun _->CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC])) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_GRAPH_RECURSOR_VALUE_APP]);;
let source_stored_rec_graph_value_theorems=["SOURCE_STORED_GRAPH_REC_VALUE",SOURCE_STORED_GRAPH_REC_VALUE;
 "SOURCE_STORED_GRAPH_REC_APPLICATION",SOURCE_STORED_GRAPH_REC_APPLICATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED REC GRAPH VALUE VERIFIED] %s\n%!" name)source_stored_rec_graph_value_theorems;;
