(* The complete temporary recursor list preserves checker services. *)
open Con_leche;;
open Source_bare_rec_head;;
open Source_bare_class_model;;
let SOURCE_BARE_RECS_FOLD_STATE = prove
 (`!rows S env cval w i p.
   SetTheory S /\ source_builtinState S cval env /\ source_formersFresh env(MAP FST rows) /\
   source_formersReady S env cval w i(MAP FST rows) /\
   ALL(\cv. source_closedWithParams(cv_lparams cv)(cv_type cv))(MAP FST rows) ==>
   source_builtinState S(source_formerReadings(MAP FST rows)i w cval)(source_consBlockRecsBare p i rows env)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_BARE;MAP;SOURCE_FORMER_READINGS] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[MAP;ALL] THEN STRIP_TAC THEN
  ABBREV_TAC `ci=CIRec(FST(h:constant_val#num))(source_majorIdxAt p i)(source_rulePrefixAt p i)[]` THEN
  ABBREV_TAC `next=MK_env(CONS ci(env_consts env))(env_tables env)` THEN
  ABBREV_TAC `nextval=extend_cval(cv_name(FST(h:constant_val#num)))((w:num->constant_val->(kname->num)->V)i(FST h))cval` THEN
  SUBGOAL_THEN `Env_find env(cv_name(FST(h:constant_val#num)))=NONE /\
    source_formersFresh next(MAP FST(t:(constant_val#num)list))` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"ci"] THEN MATCH_MP_TAC SOURCE_FRESH_CONSTANT_TAIL THEN ASM_REWRITE_TAC[toConstantVal];ALL_TAC] THEN
  SUBGOAL_THEN `source_builtinState S nextval next` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval";"ci"] THEN MATCH_MP_TAC SOURCE_BARE_REC_HEAD_STATE THEN
    EXISTS_TAC `MAP FST(t:(constant_val#num)list)` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S cval env nextval next` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval";"ci"] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
     `CIRec(FST(h:constant_val#num))(source_majorIdxAt p i)(source_rulePrefixAt p i)[]`;
     `(w:num->constant_val->(kname->num)->V)i(FST(h:constant_val#num))`]GRADED_TRANSFER_FRESH) THEN
    ASM_REWRITE_TAC[ci_name;toConstantVal] THEN ASM_MESON_TAC[SOURCE_BUILTIN_STATE];ALL_TAC] THEN
  SUBGOAL_THEN `source_formersReady S next nextval w(SUC i)(MAP FST(t:(constant_val#num)list))`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FORMERS_READY;SOURCE_FORMERS_READY_TRANSFER];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`next:kenv`;`nextval:kname->(kname->num)->V`;
    `w:num->constant_val->(kname->num)->V`;`SUC i`;`p:source_block_shape`]) THEN
  ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_BARE;MAP;SOURCE_FORMER_READINGS]);;
let SOURCE_CLASS_FER_STATE = prove
 (`!S env cval w p ms cvs cls. SetTheory S /\ source_builtinState S cval env /\
   LENGTH(cvs:constant_val list)=LENGTH(cls:num list) /\ source_formersFresh env cvs /\
   source_formersReady S env cval w 0 cvs /\ ALL(\cv. source_closedWithParams(cv_lparams cv)(cv_type cv))cvs ==>
   source_builtinState S(source_formerReadings cvs 0 w cval)(source_classFeR p ms cvs cls env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`cvs:constant_val list`;`cls:num list`;`ms:source_target_major list`]SOURCE_CLASS_FER_DECLARATIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`MAP(\q. (FST q,source_majorNumIndices(source_getDefault ms(SND q)source_defaultMajor)))
    (source_zip(cvs:constant_val list)(cls:num list))`;`S:st_ops`;`env:kenv`;
    `cval:kname->(kname->num)->V`;`w:num->constant_val->(kname->num)->V`;`0`;`p:source_block_shape`]
    SOURCE_BARE_RECS_FOLD_STATE) THEN ASM_REWRITE_TAC[GSYM SOURCE_CLASS_FER]);;
let source_bare_rec_state_theorems=[
 "SOURCE_BARE_RECS_FOLD_STATE",SOURCE_BARE_RECS_FOLD_STATE;
 "SOURCE_CLASS_FER_STATE",SOURCE_CLASS_FER_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BARE REC STATE VERIFIED] %s\n%!" name)source_bare_rec_state_theorems;;
