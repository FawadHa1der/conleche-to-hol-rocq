(* The actual rule-checking overlay uses the already constructed values,
   with empty computation rules while generated RHS terms are checked. *)
open Con_leche;;
open Source_rec_value_model;;
let SOURCE_BARE_RECS_FOLD_MODEL = prove
 (`!rows S env cval w i p.
   SetTheory S /\ GradedEnvModel S env cval /\ source_formersFresh env(MAP FST rows) /\
   source_formersReady S env cval w i(MAP FST rows) ==>
   GradedEnvModel S(source_consBlockRecsBare p i rows env)(source_formerReadings(MAP FST rows)i w cval) /\
   GradedTransfer S cval env(source_formerReadings(MAP FST rows)i w cval)(source_consBlockRecsBare p i rows env)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_BARE;MAP;SOURCE_FORMER_READINGS;GradedTransfer] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[MAP] THEN STRIP_TAC THEN
  ABBREV_TAC `ci=CIRec(FST(h:constant_val#num))(source_majorIdxAt p i)(source_rulePrefixAt p i)
    []` THEN
  ABBREV_TAC `next=MK_env(CONS ci(env_consts env))(env_tables env)` THEN
  ABBREV_TAC `nextval=extend_cval(cv_name(FST(h:constant_val#num)))
    ((w:num->constant_val->(kname->num)->V)i(FST h))cval` THEN
  SUBGOAL_THEN `Env_find env(cv_name(FST(h:constant_val#num)))=NONE /\
    source_formersFresh next(MAP FST(t:(constant_val#num)list))` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"ci"] THEN MATCH_MP_TAC SOURCE_FRESH_CONSTANT_TAIL THEN ASM_REWRITE_TAC[toConstantVal];ALL_TAC] THEN
  SUBGOAL_THEN `GradedEnvModel S next nextval` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval";"ci"] THEN MATCH_MP_TAC SOURCE_REC_HEAD_MODEL THEN
    EXISTS_TAC `MAP FST(t:(constant_val#num)list)` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S cval env nextval next` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval";"ci"] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
     `CIRec(FST(h:constant_val#num))(source_majorIdxAt p i)(source_rulePrefixAt p i)
      []`;
     `(w:num->constant_val->(kname->num)->V)i(FST(h:constant_val#num))`]GRADED_TRANSFER_FRESH) THEN
    ASM_REWRITE_TAC[ci_name;toConstantVal];ALL_TAC] THEN
  SUBGOAL_THEN `source_formersReady S next nextval w(SUC i)(MAP FST(t:(constant_val#num)list))`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FORMERS_READY;SOURCE_FORMERS_READY_TRANSFER];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`next:kenv`;`nextval:kname->(kname->num)->V`;
    `w:num->constant_val->(kname->num)->V`;`SUC i`;`p:source_block_shape`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_BARE;MAP;SOURCE_FORMER_READINGS] THEN
  ASM_MESON_TAC[SOURCE_GRADED_TRANSFER_TRANS]);;
let source_bare_rec_model_theorems=["SOURCE_BARE_RECS_FOLD_MODEL",SOURCE_BARE_RECS_FOLD_MODEL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BARE REC MODEL VERIFIED] %s\n%!" name)source_bare_rec_model_theorems;;
