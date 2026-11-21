(* Graded installation for the actual rule-bearing recursor list. Values
   are fixed before the fold, so no recursive semantic oracle is used. *)
open Con_leche;;
open Source_rec_value_lookup;;
let SOURCE_FRESH_CONSTANT_TAIL = prove
 (`!env cv rest ci. source_formersFresh env(CONS cv rest) /\ toConstantVal ci=cv ==>
   Env_find env(cv_name cv)=NONE /\
   source_formersFresh(MK_env(CONS ci(env_consts env))(env_tables env))rest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FORMERS_FRESH;MAP;SOURCE_NAME_NODUP;ALL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `x:constant_val` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(cv_name cv=cv_name x)` ASSUME_TAC THENL [ASM_MESON_TAC[MEM_MAP];ALL_TAC] THEN
  ASM_REWRITE_TAC[ENV_FIND;env_consts;find_const;ci_name] THEN ASM_MESON_TAC[ALL_MEM;ENV_FIND]);;
let SOURCE_REC_HEAD_MODEL = prove
 (`!S env cval w i cv rest mi rp rules.
   SetTheory S /\ GradedEnvModel S env cval /\ source_formersFresh env(CONS cv rest) /\
   source_formersReady S env cval w i(CONS cv rest) ==>
   GradedEnvModel S(MK_env(CONS(CIRec cv mi rp rules)(env_consts env))(env_tables env))
    (extend_cval(cv_name cv)(w i cv)cval)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FORMERS_READY] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`CIRec cv mi rp rules`;
    `(w:num->constant_val->(kname->num)->V)i cv`]SOURCE_GRADED_MODEL_EXTEND) THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal;const_value;distinctness "option"] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[SOURCE_FORMERS_FRESH;ALL;SOURCE_RESERVED_BASIS_NAMES;MEM]);;
let SOURCE_RECS_FOLD_MODEL = prove
 (`!rows S env cval w i find p.
   SetTheory S /\ GradedEnvModel S env cval /\ source_formersFresh env(MAP FST rows) /\
   source_formersReady S env cval w i(MAP FST rows) ==>
   GradedEnvModel S(source_consBlockRecsT find p i rows env)(source_recReadings rows i w cval) /\
   GradedTransfer S cval env(source_recReadings rows i w cval)(source_consBlockRecsT find p i rows env)`,
  REWRITE_TAC[SOURCE_REC_READINGS] THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T;MAP;SOURCE_FORMER_READINGS;GradedTransfer] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[MAP] THEN STRIP_TAC THEN
  ABBREV_TAC `ci=CIRec(FST(h:constant_val#source_target_major#kexpr list))(source_majorIdxAt p i)(source_rulePrefixAt p i)
    (source_tgtStoredRules find(FST h)(source_rulePrefixAt p i)(FST(SND h))(SND(SND h)))` THEN
  ABBREV_TAC `next=MK_env(CONS ci(env_consts env))(env_tables env)` THEN
  ABBREV_TAC `nextval=extend_cval(cv_name(FST(h:constant_val#source_target_major#kexpr list)))
    ((w:num->constant_val->(kname->num)->V)i(FST h))cval` THEN
  SUBGOAL_THEN `Env_find env(cv_name(FST(h:constant_val#source_target_major#kexpr list)))=NONE /\
    source_formersFresh next(MAP FST(t:(constant_val#source_target_major#kexpr list)list))` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"ci"] THEN MATCH_MP_TAC SOURCE_FRESH_CONSTANT_TAIL THEN ASM_REWRITE_TAC[toConstantVal];ALL_TAC] THEN
  SUBGOAL_THEN `GradedEnvModel S next nextval` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval";"ci"] THEN MATCH_MP_TAC SOURCE_REC_HEAD_MODEL THEN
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
let source_rec_value_model_theorems=[
 "SOURCE_FRESH_CONSTANT_TAIL",SOURCE_FRESH_CONSTANT_TAIL;
 "SOURCE_REC_HEAD_MODEL",SOURCE_REC_HEAD_MODEL;
 "SOURCE_RECS_FOLD_MODEL",SOURCE_RECS_FOLD_MODEL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE REC VALUE MODEL VERIFIED] %s\n%!" name)source_rec_value_model_theorems;;
