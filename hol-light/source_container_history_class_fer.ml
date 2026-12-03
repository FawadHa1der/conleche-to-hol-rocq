(* The executed generated-type loop supplies the prefix side condition for
   the complete temporary recursor overlay and its constructed services. *)
open Con_leche;;
open Source_rec_stage;;

open Source_container_history_bare_fold;;
open Source_checked_bare_runtime_shape;;
open Source_bare_class_model;;
open Source_block_telescope;;
let SOURCE_CONTAINER_HISTORY_CLASS_FER = prove
 (`!S env cval w p g r incoming cvs cls. SetTheory S /\ source_containerHistoryState S cval env /\
   LENGTH(cvs:constant_val list)=LENGTH(cls:num list) /\ source_formersFresh env cvs /\
   source_formersReady S env cval w 0 cvs /\ ALL(\cv. source_closedWithParams(cv_lparams cv)(cv_type cv))cvs /\
   source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)incoming cls=INR cvs ==>
   source_containerHistoryState S(source_formerReadings cvs 0 w cval)(source_classFeR p(source_genClasses g)cvs cls env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `rows=MAP(\q. (FST q,source_majorNumIndices(source_getDefault(source_genClasses g)(SND q)source_defaultMajor)))
    (source_zip(cvs:constant_val list)(cls:num list))` THEN
  SUBGOAL_THEN `MAP FST(rows:(constant_val#num)list)=cvs` ASSUME_TAC THENL
   [EXPAND_TAC "rows" THEN MATCH_MP_TAC SOURCE_CLASS_FER_DECLARATIONS THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `!j. j<LENGTH(rows:(constant_val#num)list) ==>
    source_rulePrefixAt p(0+j)<=source_majorIdxAt p(0+j)+1` ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
    SUBGOAL_THEN `j<LENGTH(cvs:constant_val list)` ASSUME_TAC THENL
     [MP_TAC(AP_TERM `LENGTH:constant_val list->num`(ASSUME `MAP FST(rows:(constant_val#num)list)=cvs`)) THEN
      REWRITE_TAC[LENGTH_MAP] THEN DISCH_THEN(fun th->REWRITE_TAC[GSYM th]) THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    MATCH_MP_TAC SOURCE_CHECKED_REC_PREFIX_BOUND THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`g:source_class_gen`;`incoming:constant_val list`;
      `cls:num list`;`cvs:constant_val list`;`EL j(cvs:constant_val list)`] THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  MP_TAC(SPECL[`rows:(constant_val#num)list`;`S:st_ops`;`env:kenv`;
    `cval:kname->(kname->num)->V`;`w:num->constant_val->(kname->num)->V`;`0`;`p:source_block_shape`]
    SOURCE_CONTAINER_HISTORY_BARE_RECS_FOLD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];EXPAND_TAC "rows" THEN ASM_REWRITE_TAC[GSYM SOURCE_CLASS_FER]]);;
let source_container_history_class_fer_theorems=["SOURCE_CONTAINER_HISTORY_CLASS_FER",SOURCE_CONTAINER_HISTORY_CLASS_FER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE HISTORY CLASS FER VERIFIED] %s\n%!" name)source_container_history_class_fer_theorems;;
