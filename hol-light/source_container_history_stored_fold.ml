(* The complete final store is classified by exact old lookup preservation
   or the concrete generated-history record of its actual selected row. *)
open Con_leche;;
open Source_container_history_retained_entry;;
open Source_container_recursor_history;;
open Source_rec_value_lookup;;
open Source_block_telescope;;
let SOURCE_CONTAINER_HISTORY_STORED_RECS = prove
 (`!S env cval next rows find p i.
   source_containerRecursorHistoryState S cval env /\
   GradedTransfer S cval env next(source_consBlockRecsT find p i rows env) /\
   source_retainedNames cval env next(source_consBlockRecsT find p i rows env) /\
   (!j row. source_nthOption rows j=SOME row ==>
    source_containerGeneratedHistory S next(source_consBlockRecsT find p i rows env)(cv_name(FST row))) ==>
   source_containerRecursorHistoryState S next(source_consBlockRecsT find p i rows env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CONTAINER_RECURSOR_HISTORY_STATE] THEN
  MAP_EVERY X_GEN_TAC[`c:kname`;`cv:constant_val`;`mi:num`;`rp:num`;`rules:rec_rule list`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `MEM(c:kname)(MAP(\q:constant_val#source_target_major#kexpr list. cv_name(FST q))rows)` THENL
   [REPEAT DISJ2_TAC THEN
    UNDISCH_TAC `MEM(c:kname)(MAP(\q:constant_val#source_target_major#kexpr list. cv_name(FST q))rows)` THEN
    REWRITE_TAC[MEM_MAP] THEN
    DISCH_THEN(X_CHOOSE_THEN `row:constant_val#source_target_major#kexpr list` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?j. source_nthOption rows j=SOME(row:constant_val#source_target_major#kexpr list)`
     STRIP_ASSUME_TAC THENL
      [MP_TAC(ASSUME `MEM(row:constant_val#source_target_major#kexpr list)rows`) THEN
       REWRITE_TAC[MEM_EXISTS_EL] THEN DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
       EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN];
       ASM_MESON_TAC[]];
    MATCH_MP_TAC SOURCE_CONTAINER_RECURSOR_HISTORY_RETAINED_ENTRY THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`;`cv:constant_val`;`mi:num`;`rp:num`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL[`rows:(constant_val#source_target_major#kexpr list)list`;`find:kname->constant_info option`;
      `p:source_block_shape`;`i:num`;`env:kenv`;`c:kname`]SOURCE_RECS_LOOKUP_OTHER) THEN ASM_MESON_TAC[]]);;

let source_container_history_stored_fold_theorems=[
 "SOURCE_CONTAINER_HISTORY_STORED_RECS",SOURCE_CONTAINER_HISTORY_STORED_RECS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER HISTORY PRESERVATION VERIFIED] %s\n%!" name)source_container_history_stored_fold_theorems;;
