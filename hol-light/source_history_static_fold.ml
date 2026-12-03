(* Rule storage preserves the static checker state while the new concrete
   recursor histories are assembled for the complete final store. *)
open Con_leche;;
open Source_history_static_state;;
open Source_rec_value_model;;
open Source_rec_value_lookup;;
open Source_rec_store;;
open Source_former_fold;;
open Source_basis_grading;;
open Recursor_transfer;;
let SOURCE_HISTORY_STATIC_RECS_FOLD = prove
 (`!rows S env cval w i find p.
   SetTheory S /\ source_historyStaticState S cval env /\ source_formersFresh env(MAP FST rows) /\
   source_formersReady S env cval w i(MAP FST rows) /\
   ALL(\cv. source_closedWithParams(cv_lparams cv)(cv_type cv))(MAP FST rows) ==>
   source_historyStaticState S(source_recReadings rows i w cval)(source_consBlockRecsT find p i rows env) /\
   GradedTransfer S cval env(source_recReadings rows i w cval)(source_consBlockRecsT find p i rows env)`,
  REWRITE_TAC[SOURCE_REC_READINGS] THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T;MAP;SOURCE_FORMER_READINGS;GradedTransfer] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[MAP;ALL] THEN STRIP_TAC THEN
  ABBREV_TAC `ci=CIRec(FST(h:constant_val#source_target_major#kexpr list))(source_majorIdxAt p i)(source_rulePrefixAt p i)
    (source_tgtStoredRules find(FST h)(source_rulePrefixAt p i)(FST(SND h))(SND(SND h)))` THEN
  ABBREV_TAC `next=MK_env(CONS ci(env_consts env))(env_tables env)` THEN
  ABBREV_TAC `nextval=extend_cval(cv_name(FST(h:constant_val#source_target_major#kexpr list)))
    ((w:num->constant_val->(kname->num)->V)i(FST h))cval` THEN
  SUBGOAL_THEN `Env_find env(cv_name(FST(h:constant_val#source_target_major#kexpr list)))=NONE /\
    source_formersFresh next(MAP FST(t:(constant_val#source_target_major#kexpr list)list))` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"ci"] THEN MATCH_MP_TAC SOURCE_FRESH_CONSTANT_TAIL THEN ASM_REWRITE_TAC[toConstantVal];ALL_TAC] THEN
  SUBGOAL_THEN `source_historyStaticState S nextval next` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval";"ci"] THEN MATCH_MP_TAC SOURCE_HISTORY_STATIC_REC_HEAD THEN
    EXISTS_TAC `MAP FST(t:(constant_val#source_target_major#kexpr list)list)` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S cval env nextval next` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval";"ci"] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
     `CIRec(FST(h:constant_val#source_target_major#kexpr list))(source_majorIdxAt p i)(source_rulePrefixAt p i)
      (source_tgtStoredRules find(FST h)(source_rulePrefixAt p i)(FST(SND h))(SND(SND h)))`;
     `(w:num->constant_val->(kname->num)->V)i(FST(h:constant_val#source_target_major#kexpr list))`]GRADED_TRANSFER_FRESH) THEN
    ASM_REWRITE_TAC[ci_name;toConstantVal];ALL_TAC] THEN
  SUBGOAL_THEN `source_formersReady S next nextval w(SUC i)(MAP FST(t:(constant_val#source_target_major#kexpr list)list))`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FORMERS_READY;SOURCE_FORMERS_READY_TRANSFER];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`next:kenv`;`nextval:kname->(kname->num)->V`;
    `w:num->constant_val->(kname->num)->V`;`SUC i`;`find:kname->constant_info option`;`p:source_block_shape`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T;MAP;SOURCE_FORMER_READINGS] THEN
  ASM_MESON_TAC[SOURCE_GRADED_TRANSFER_TRANS]);;
let source_history_static_fold_theorems=["SOURCE_HISTORY_STATIC_RECS_FOLD",SOURCE_HISTORY_STATIC_RECS_FOLD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE HISTORY STATIC FOLD VERIFIED] %s\n%!" name)source_history_static_fold_theorems;;
