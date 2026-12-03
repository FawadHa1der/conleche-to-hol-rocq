(* Historical generated recursor heads retain their concrete graph values
   under later name/metadata-preserving declaration installations. Runtime
   arguments may use the later environment and are not transported back. *)
open Con_leche;;
open Source_declaration_checks;;
open Source_stored_rec_graph_value;;
open Source_resolution_reading;;
open Source_rec_names_accepted;;
open Source_rec_value_lookup;;
let SOURCE_GENERATED_RECURSOR_RESOLVED = prove
 (`!r env p nested params tbl rd ms cvs block rows j row find.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR rows /\ source_nthOption rows j=SOME row ==>
   source_resolved(source_consBlockRecsT find p 0 rows env)(cv_name(FST row))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nameNodup(MAP(\q:constant_val#source_target_major#kexpr list. cv_name(FST q))rows)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GEN_REC_NAMES_NODUP THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`nested:bool`;`params:kexpr list`;
      `tbl:source_nest_ctor_nf list`;`rd:source_class_read`;`ms:source_target_major list`;`cvs:constant_val list`;
      `block:constant_info list`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`rows:(constant_val#source_target_major#kexpr list)list`;`find:kname->constant_info option`;
    `p:source_block_shape`;`0`;`env:kenv`;`j:num`;`row:constant_val#source_target_major#kexpr list`]SOURCE_RECS_LOOKUP_INDEX) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[ADD_CLAUSES;SOURCE_RESOLVED] THEN DISCH_THEN(fun th->REWRITE_TAC[th;distinctness "option"]));;
let SOURCE_RETAINED_STORED_GRAPH_REC_VALUE = prove
 (`!S cval env blocks g rd r p nested params tbl ms cvs block rows envR incoming gens recOf j q phi rho us find runtimeVal runtimeEnv.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR rows /\
   source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)incoming(source_readClasses rd)=INR gens /\
   source_classRecsRulesOk r env envR g recOf gens(source_readClasses rd)=INR rows /\ source_nthOption rows j=SOME q /\
   source_retainedNames(source_graphRecReadings S cval env blocks g rd rows)
    (source_consBlockRecsT find p 0 rows env)runtimeVal runtimeEnv ==>
   ?c fvs major. source_nthOption(source_readClasses rd)j=SOME c /\ source_getDefault(source_readClasses rd)j 0=c /\
    MEM c(source_readClasses rd) /\ cv_lparams(FST q)=source_recCommonLps p /\
    source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
    source_classGenRecTy g c=SOME(cv_type(FST q)) /\
    interp S runtimeVal runtimeEnv(EConst(cv_name(FST q))us)phi rho=
     source_graphRecursorValue S cval env blocks(Level_substFn phi(source_recCommonLps p)us)(\i. st_empty S)g rd c fvs major`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_STORED_GRAPH_REC_VALUE)))SOURCE_STORED_GRAPH_REC_VALUE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `major:kexpr` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC[`c:num`;`fvs:kexpr list`;`major:kexpr`] THEN
  EVERY(List.init 6(fun _->CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC])) THEN
  TRANS_TAC EQ_TRANS `interp S(source_graphRecReadings S cval env blocks g rd rows)
    (source_consBlockRecsT find p 0 rows env)(EConst(cv_name(FST(q:constant_val#source_target_major#kexpr list)))us)phi rho` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RESOLVED_CONST_READING THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    MATCH_MP_TAC SOURCE_GENERATED_RECURSOR_RESOLVED THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`nested:bool`;`params:kexpr list`;`tbl:source_nest_ctor_nf list`;
      `rd:source_class_read`;`ms:source_target_major list`;`cvs:constant_val list`;`block:constant_info list`;`j:num`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM(fun th->let _,body=strip_forall(concl th) in
      if is_eq body && is_comb(lhs body) then MATCH_ACCEPT_TAC(SPEC `find:kname->constant_info option`th)
      else failwith "stored head value")]);;
let source_retained_stored_graph_value_theorems=[
 "SOURCE_GENERATED_RECURSOR_RESOLVED",SOURCE_GENERATED_RECURSOR_RESOLVED;
 "SOURCE_RETAINED_STORED_GRAPH_REC_VALUE",SOURCE_RETAINED_STORED_GRAPH_REC_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RETAINED STORED GRAPH VALUE VERIFIED] %s\n%!" name)source_retained_stored_graph_value_theorems;;
