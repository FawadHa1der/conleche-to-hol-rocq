(* Recursive heads generated with the block's own level parameters use
   one exact declared valuation, including elimination and Prop levels. *)
open Con_leche;;
open Source_rec_common_levels;;
open Source_ctor_universe_values;;
let SOURCE_SELECTED_GRAPH_REC_PROJECTED = prove
 (`!S cval env blocks g rd r p nested params tbl ms cvs block rows envR incoming gens c name find phi rho us.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR rows /\
   source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)incoming(source_readClasses rd)=INR gens /\
   source_classRecsRulesOk r env envR g(source_classRecOf(source_readClasses rd)gens)gens(source_readClasses rd)=INR rows /\
   LENGTH gens=LENGTH(source_readClasses rd) /\ source_classRecOf(source_readClasses rd)gens c=SOME name ==>
   ?j q fvs major. source_nthOption rows j=SOME q /\ cv_name(FST q)=name /\
    cv_lparams(FST q)=source_recCommonLps p /\
    source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
    source_classGenRecTy g c=SOME(cv_type(FST q)) /\
    interp S(source_graphRecReadings S cval env blocks g rd rows)(source_consBlockRecsT find p 0 rows env)
      (EConst name(MAP LParam(source_recCommonLps p)))(Level_substFn phi(source_recCommonLps p)us)rho=
    source_graphRecursorValue S cval env blocks(Level_substFn phi(source_recCommonLps p)us)(\i. st_empty S)g rd c fvs major`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;
    `g:source_class_gen`;`rd:source_class_read`;`r:source_calls`;`p:source_block_shape`;`nested:bool`;
    `params:kexpr list`;`tbl:source_nest_ctor_nf list`;`ms:source_target_major list`;`cvs:constant_val list`;
    `block:constant_info list`;`rows:(constant_val#source_target_major#kexpr list)list`;`envR:kenv`;
    `incoming:constant_val list`;`gens:constant_val list`;`c:num`;`name:kname`;
    `find:kname->constant_info option`;`Level_substFn phi(source_recCommonLps p)us`;`rho:num->V`;
    `MAP LParam(source_recCommonLps p)`]SOURCE_SELECTED_GRAPH_REC_CONSTANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `q:constant_val#source_target_major#kexpr list`
    (X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `major:kexpr` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `cv_lparams(FST(q:constant_val#source_target_major#kexpr list))=source_recCommonLps p` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`nested:bool`;`params:kexpr list`;
      `tbl:source_nest_ctor_nf list`;`rd:source_class_read`;`ms:source_target_major list`;`cvs:constant_val list`;
      `block:constant_info list`;`rows:(constant_val#source_target_major#kexpr list)list`;`envR:kenv`;`g:source_class_gen`;
      `incoming:constant_val list`;`gens:constant_val list`;`source_classRecOf(source_readClasses rd)gens`;`j:num`;
      `q:constant_val#source_target_major#kexpr list`]SOURCE_ACCEPTED_REC_COMMON_LPS) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`j:num`;`q:constant_val#source_target_major#kexpr list`;`fvs:kexpr list`;`major:kexpr`] THEN
  ASM_REWRITE_TAC[SOURCE_DECLARED_SUBST_RESTRICT]);;
let source_rec_projected_assignment_theorems=["SOURCE_SELECTED_GRAPH_REC_PROJECTED",SOURCE_SELECTED_GRAPH_REC_PROJECTED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE REC PROJECTED ASSIGNMENT VERIFIED] %s\n%!" name)source_rec_projected_assignment_theorems;;
