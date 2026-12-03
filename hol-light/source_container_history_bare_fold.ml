(* The complete temporary recursor list preserves checker services. *)
open Con_leche;;
open Recursor_transfer;;
open Source_block_metadata;;
open Source_former_fold;;
open Source_rec_value_model;;

open Source_container_history_bare_head;;
open Source_container_history_state;;
open Source_bare_class_model;;
let SOURCE_CONTAINER_HISTORY_BARE_RECS_FOLD = prove
 (`!rows S env cval w i p.
   SetTheory S /\ source_containerHistoryState S cval env /\ source_formersFresh env(MAP FST rows) /\
   source_formersReady S env cval w i(MAP FST rows) /\
   ALL(\cv. source_closedWithParams(cv_lparams cv)(cv_type cv))(MAP FST rows) /\
   (!j. j<LENGTH rows ==> source_rulePrefixAt p(i+j)<=source_majorIdxAt p(i+j)+1) ==>
   source_containerHistoryState S(source_formerReadings(MAP FST rows)i w cval)(source_consBlockRecsBare p i rows env)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_BARE;MAP;SOURCE_FORMER_READINGS] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[MAP;ALL] THEN STRIP_TAC THEN
  ABBREV_TAC `ci=CIRec(FST(h:constant_val#num))(source_majorIdxAt p i)(source_rulePrefixAt p i)[]` THEN
  ABBREV_TAC `next=MK_env(CONS ci(env_consts env))(env_tables env)` THEN
  ABBREV_TAC `nextval=extend_cval(cv_name(FST(h:constant_val#num)))((w:num->constant_val->(kname->num)->V)i(FST h))cval` THEN
  SUBGOAL_THEN `Env_find env(cv_name(FST(h:constant_val#num)))=NONE /\
    source_formersFresh next(MAP FST(t:(constant_val#num)list))` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"ci"] THEN MATCH_MP_TAC SOURCE_FRESH_CONSTANT_TAIL THEN ASM_REWRITE_TAC[toConstantVal];ALL_TAC] THEN
  SUBGOAL_THEN `source_containerHistoryState S nextval next` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval";"ci"] THEN MATCH_MP_TAC SOURCE_CONTAINER_HISTORY_BARE_REC_HEAD THEN
    EXISTS_TAC `MAP FST(t:(constant_val#num)list)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_ACCEPT_TAC(REWRITE_RULE[ADD_CLAUSES;LENGTH;LT_0]
      (SPEC `0`(ASSUME `!j. j<LENGTH(CONS(h:constant_val#num)t) ==>
        source_rulePrefixAt p(i+j)<=source_majorIdxAt p(i+j)+1`)));ALL_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S cval env nextval next` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval";"ci"] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
     `CIRec(FST(h:constant_val#num))(source_majorIdxAt p i)(source_rulePrefixAt p i)[]`;
     `(w:num->constant_val->(kname->num)->V)i(FST(h:constant_val#num))`]GRADED_TRANSFER_FRESH) THEN
    ASM_REWRITE_TAC[ci_name;toConstantVal] THEN ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE];ALL_TAC] THEN
  SUBGOAL_THEN `source_formersReady S next nextval w(SUC i)(MAP FST(t:(constant_val#num)list))`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FORMERS_READY;SOURCE_FORMERS_READY_TRANSFER];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`next:kenv`;`nextval:kname->(kname->num)->V`;
    `w:num->constant_val->(kname->num)->V`;`SUC i`;`p:source_block_shape`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[ADD_CLAUSES] THEN
    MATCH_ACCEPT_TAC(REWRITE_RULE[LENGTH;LT_SUC;ADD_CLAUSES;ASSUME `j<LENGTH(t:(constant_val#num)list)`]
     (SPEC `SUC j`(ASSUME `!j. j<LENGTH(CONS(h:constant_val#num)t) ==>
       source_rulePrefixAt p(i+j)<=source_majorIdxAt p(i+j)+1`)));
    ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_BARE;MAP;SOURCE_FORMER_READINGS]]);;
let source_container_history_bare_fold_theorems=["SOURCE_CONTAINER_HISTORY_BARE_RECS_FOLD",SOURCE_CONTAINER_HISTORY_BARE_RECS_FOLD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE HISTORY BARE FOLD VERIFIED] %s\n%!" name)source_container_history_bare_fold_theorems;;
