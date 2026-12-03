(* The actual graded, nonpoint installed-recursion application supplies
   all old constructor-model input fits through the concrete curried value. *)
open Con_leche;;
open Source_stored_rec_graph_value;;
open Source_stored_rec_argument_layout;;
open Source_graph_slots_fit;;
let SOURCE_STORED_REC_GRADED_INPUT = prove
 (`!S cval env blocks g rd r p nested params tbl ms cvs block rows envR incoming gens recOf j q phi rho us find args.
   let next=source_graphRecReadings S cval env blocks g rd rows in
   let out=source_consBlockRecsT find p 0 rows env in
   SetTheory S /\ source_generationReady g /\ source_genRecCheck r env p nested params tbl rd ms cvs block=INR rows /\
   source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)incoming(source_readClasses rd)=INR gens /\
   source_classRecsRulesOk r env envR g recOf gens(source_readClasses rd)=INR rows /\ source_nthOption rows j=SOME q /\
   LENGTH(args:kexpr list)=source_majorIdxAt p j+1 /\
   GradedDenoted S next out(mkAppN(EConst(cv_name(FST q))us)args)phi rho /\
   ~(interp S next out(mkAppN(EConst(cv_name(FST q))us)args)phi rho=st_pt S) ==>
   ?c fvs major. source_nthOption(source_readClasses rd)j=SOME c /\ source_getDefault(source_readClasses rd)j 0=c /\
    MEM c(source_readClasses rd) /\ cv_lparams(FST q)=source_recCommonLps p /\
    source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
    source_classGenRecTy g c=SOME(cv_type(FST q)) /\
    source_rulePrefixAt p j=LENGTH(source_genPrefix g) /\
    source_majorIdxAt p j=LENGTH(source_genPrefix g)+LENGTH fvs /\
    source_spineFit S cval env(Level_substFn phi(source_recCommonLps p)us)(\i. st_empty S)
      (source_recursorFields g fvs major)(MAP(\a. interp S next out a phi rho)args)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_STORED_GRAPH_REC_VALUE)))SOURCE_STORED_GRAPH_REC_VALUE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `major:kexpr` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL(List.map(vsubst[`j:num`,`i:num`])
    (fst(strip_forall(concl SOURCE_STORED_RECURSOR_ARITY))))SOURCE_STORED_RECURSOR_ARITY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC[`c:num`;`fvs:kexpr list`;`major:kexpr`] THEN
  EVERY(List.init 8(fun _->CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC])) THEN
  MP_TAC(SPECL[`args:kexpr list`;`S:st_ops`;`source_graphRecReadings S cval env blocks g rd rows`;
    `source_consBlockRecsT find p 0 rows env`;`phi:kname->num`;`rho:num->V`;
    `EConst(cv_name(FST(q:constant_val#source_target_major#kexpr list)))us`]GRADED_SPINE_INV) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;
    `Level_substFn phi(source_recCommonLps p)us`;`\i:num. st_empty S`;`g:source_class_gen`;`rd:source_class_read`;
    `c:num`;`fvs:kexpr list`;`major:kexpr`;
    `MAP(\a. interp S(source_graphRecReadings S cval env blocks g rd rows)(source_consBlockRecsT find p 0 rows env)a phi rho)args`]
    SOURCE_GRAPH_RECURSOR_SLOTS_FIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_MAP] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(fun th->let _,b=strip_forall(concl th) in if is_eq b && is_comb(lhs b) then
       MP_TAC(SPEC `find:kname->constant_info option`th) else failwith "head") THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM(fun th->let _,b=strip_forall(concl th) in if is_eq b && is_comb(lhs b) then
       MP_TAC(SPEC `find:kname->constant_info option`th) else failwith "head") THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[GSYM SPINE_INTERP_APPS] THEN FIRST_ASSUM ACCEPT_TAC];
    MESON_TAC[]]);;
let source_stored_rec_graded_input_theorems=["SOURCE_STORED_REC_GRADED_INPUT",SOURCE_STORED_REC_GRADED_INPUT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED REC GRADED INPUT VERIFIED] %s\n%!" name)source_stored_rec_graded_input_theorems;;
