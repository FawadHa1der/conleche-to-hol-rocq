(* Recover the exact generated signature and concrete assigned value for
   the callee selected by the successful source recursor-name lookup. *)
open Con_leche;;
open Source_graph_rec_assignment;;
open Source_rec_names_accepted;;
open Source_rec_callee_position;;
let SOURCE_STORED_REC_GENERATED_SIGNATURE = prove
 (`!r env envR g k rcs incoming classes gens recOf rows j q.
   source_classRecTysOk r env g k rcs incoming classes=INR gens /\
   source_classRecsRulesOk r env envR g recOf gens classes=INR rows /\ source_nthOption rows j=SOME q ==>
   ?c fvs major. source_nthOption classes j=SOME c /\ source_getDefault classes j 0=c /\ MEM c classes /\
    source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
    source_classGenRecTy g c=SOME(cv_type(FST q)) /\ source_classConstOk r env(FST q)=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`gens:constant_val list`;`classes:num list`;`r:source_calls`;`env:kenv`;`envR:kenv`;
    `g:source_class_gen`;`recOf:num->kname option`;`rows:(constant_val#source_target_major#kexpr list)list`;
    `j:num`;`q:constant_val#source_target_major#kexpr list`]SOURCE_CLASS_RECS_RULES_INDEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`rcs:source_rec_shape list`;`r:source_calls`;`env:kenv`;`g:source_class_gen`;`k:num`;
    `incoming:constant_val list`;`classes:num list`;`gens:constant_val list`;`j:num`;
    `FST(q:constant_val#source_target_major#kexpr list)`]SOURCE_CLASS_REC_TYPES_INDEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `rc:source_rec_shape`(X_CHOOSE_THEN `cv:constant_val`
    (X_CHOOSE_THEN `c':num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `c':num=c` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`g:source_class_gen`;`k:num`;`rc:source_rec_shape`;
    `cv:constant_val`;`c:num`;`FST(q:constant_val#source_target_major#kexpr list)`]SOURCE_CLASS_REC_TY_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?fvs major. source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major)`
   (X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `major:kexpr` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_GEN_REC_TY_RUN];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`c:num`;`fvs:kexpr list`;`major:kexpr`] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `source_nthOption(classes:num list)j=SOME c` THEN REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[MEM_EL]);;
let SOURCE_SELECTED_GRAPH_REC_CONSTANT = prove
 (`!S cval env blocks g rd r p nested params tbl ms cvs block rows envR incoming gens c name find phi rho us.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR rows /\
   source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)incoming(source_readClasses rd)=INR gens /\
   source_classRecsRulesOk r env envR g(source_classRecOf(source_readClasses rd)gens)gens(source_readClasses rd)=INR rows /\
   LENGTH gens=LENGTH(source_readClasses rd) /\ source_classRecOf(source_readClasses rd)gens c=SOME name ==>
   ?j q fvs major. source_nthOption rows j=SOME q /\ cv_name(FST q)=name /\
    source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
    source_classGenRecTy g c=SOME(cv_type(FST q)) /\
    interp S(source_graphRecReadings S cval env blocks g rd rows)(source_consBlockRecsT find p 0 rows env)
      (EConst name us)phi rho=
    source_graphRecursorValue S cval env blocks(Level_substFn phi(cv_lparams(FST q))us)(\i. st_empty S)g rd c fvs major`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`gens:constant_val list`;`source_readClasses rd`;`r:source_calls`;`env:kenv`;`envR:kenv`;
    `g:source_class_gen`;`source_classRecOf(source_readClasses rd)gens`;`rows:(constant_val#source_target_major#kexpr list)list`;
    `c:num`;`name:kname`]SOURCE_CLASS_REC_OF_ROW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `q:constant_val#source_target_major#kexpr list` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`envR:kenv`;`g:source_class_gen`;`source_blockK p`;`source_bs_recs p`;
    `incoming:constant_val list`;`source_readClasses rd`;`gens:constant_val list`;`source_classRecOf(source_readClasses rd)gens`;
    `rows:(constant_val#source_target_major#kexpr list)list`;`j:num`;`q:constant_val#source_target_major#kexpr list`]
    SOURCE_STORED_REC_GENERATED_SIGNATURE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':num`(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `major:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `c':num=c` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`j:num`;`q:constant_val#source_target_major#kexpr list`;`fvs:kexpr list`;`major:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_GRAPH_REC_INSTALLED_CONSTANT THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_GEN_REC_NAMES_NODUP]);;
let source_rec_selected_assignment_theorems=[
 "SOURCE_STORED_REC_GENERATED_SIGNATURE",SOURCE_STORED_REC_GENERATED_SIGNATURE;
 "SOURCE_SELECTED_GRAPH_REC_CONSTANT",SOURCE_SELECTED_GRAPH_REC_CONSTANT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE REC SELECTED ASSIGNMENT VERIFIED] %s\n%!" name)source_rec_selected_assignment_theorems;;
