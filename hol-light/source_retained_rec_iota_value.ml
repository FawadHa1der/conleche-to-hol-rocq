(* Actual iota dispatch evaluates the source application by the concrete
   fitted graph, using argument fit recovered from its checked input. *)
open Con_leche;;
open Source_rec_names_accepted;;

open Source_retained_rec_iota_input;;
open Source_retained_graph_fitting_value;;
let SOURCE_RETAINED_REC_IOTA_VALUE = prove
 (`!S cval env blocks g rd r p nested params tbl ms cvs block rows envR incoming gens recOf j q phi rho us find
     mode calls d e result runtimeVal runtimeEnv.
   let next=runtimeVal in
   let out=runtimeEnv in
   source_retainedNames(source_graphRecReadings S cval env blocks g rd rows)(source_consBlockRecsT find p 0 rows env)runtimeVal runtimeEnv /\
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
     source_graphRecursorLeaf S cval env blocks(Level_substFn phi(source_recCommonLps p)us)(\i. st_empty S)g rd c fvs
       (MAP(\a. interp S next out(source_readAt d a)phi rho)(getAppArgs e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_RETAINED_REC_IOTA_INPUT)))SOURCE_RETAINED_REC_IOTA_INPUT) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `major:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_nameNodup(MAP(\q:constant_val#source_target_major#kexpr list. cv_name(FST q))rows)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GEN_REC_NAMES_NODUP THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`nested:bool`;`params:kexpr list`;
      `tbl:source_nest_ctor_nf list`;`rd:source_class_read`;`ms:source_target_major list`;`cvs:constant_val list`;
      `block:constant_info list`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`c:num`;`fvs:kexpr list`;`major:kexpr`] THEN
  EVERY(List.init 9(fun _->CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC])) THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_RETAINED_GRAPH_FITTING_VALUE)))SOURCE_RETAINED_GRAPH_FITTING_VALUE) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ASM_REWRITE_TAC[]);;
let source_retained_rec_iota_value_theorems=["SOURCE_RETAINED_REC_IOTA_VALUE",SOURCE_RETAINED_REC_IOTA_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RETAINED REC IOTA VALUE VERIFIED] %s\n%!" name)source_retained_rec_iota_value_theorems;;
