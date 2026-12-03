(* Empty-rule recursor entries preserve the existing checker services. *)
open Con_leche;;
open Source_builtin_transfer;;
open Source_builtin_state;;
open Source_rec_value_model;;
let SOURCE_BUILTIN_RECURSORS_BARE = prove
 (`!S cval env cv mi rp value. source_builtinRecursors S cval env /\ Env_find env(cv_name cv)=NONE ==>
   source_builtinRecursors S(extend_cval(cv_name cv)value cval)
    (MK_env(CONS(CIRec cv mi rp [])(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_BUILTIN_RECURSORS] THEN
  MAP_EVERY X_GEN_TAC[`c:kname`;`cv2:constant_val`;`mi2:num`;`rp2:num`;`rules:rec_rule list`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `c=cv_name cv` THENL
   [UNDISCH_TAC `Env_find(MK_env(CONS(CIRec cv mi rp [])(env_consts env))(env_tables env))c=SOME(CIRec cv2 mi2 rp2 rules)` THEN
    ASM_REWRITE_TAC[ENV_FIND;env_consts;find_const;ci_name;toConstantVal;injectivity "option";injectivity "constant_info"] THEN
    MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find env c=SOME(CIRec cv2 mi2 rp2 rules)` ASSUME_TAC THENL
   [UNDISCH_TAC `Env_find(MK_env(CONS(CIRec cv mi rp [])(env_consts env))(env_tables env))c=SOME(CIRec cv2 mi2 rp2 rules)` THEN
    ASM_REWRITE_TAC[ENV_FIND;env_consts;find_const;ci_name;toConstantVal;EQ_SYM_EQ];ALL_TAC] THEN
  UNDISCH_TAC `source_builtinRecursors S cval env` THEN REWRITE_TAC[SOURCE_BUILTIN_RECURSORS] THEN
  DISCH_THEN(MP_TAC o SPECL[`c:kname`;`cv2:constant_val`;`mi2:num`;`rp2:num`;`rules:rec_rule list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`CIRec cv mi rp []`;`value:(kname->num)->V`]
    SOURCE_QUOT_INTERPRETATION_EXTEND) THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`CIRec cv mi rp []`;`value:(kname->num)->V`]
    NAT_INTERPRETATION_EXTEND) THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`CIRec cv mi rp []`;`value:(kname->num)->V`]
    EQ_INTERPRETATION_EXTEND) THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal] THEN
  ASM_MESON_TAC[SOURCE_LOOKUP_GROWTH;SOURCE_LOOKUP_GROWTH_FRESH;ci_name;toConstantVal]);;
let SOURCE_BARE_REC_HEAD_STATE = prove
 (`!S env cval w i cv rest mi rp.
   SetTheory S /\ source_builtinState S cval env /\ source_formersFresh env(CONS cv rest) /\
   source_formersReady S env cval w i(CONS cv rest) /\ source_closedWithParams(cv_lparams cv)(cv_type cv) ==>
   source_builtinState S(extend_cval(cv_name cv)(w i cv)cval)
     (MK_env(CONS(CIRec cv mi rp [])(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_find env(cv_name cv)=NONE /\ ~MEM(cv_name cv)source_reservedBasisNames` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FORMERS_FRESH;ALL;SOURCE_FORMERS_READY];ALL_TAC] THEN
  UNDISCH_TAC `source_builtinState S cval env` THEN REWRITE_TAC[SOURCE_BUILTIN_STATE] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_BUILTIN_STATE] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_REC_HEAD_MODEL THEN EXISTS_TAC `rest:constant_val list` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_SCOPE_CONS THEN ASM_REWRITE_TAC[SOURCE_CONSTANT_SCOPED;toConstantVal;const_value;distinctness "option"];
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIRec cv mi rp []`;
      `(w:num->constant_val->(kname->num)->V)i cv`]SOURCE_NAT_CERTIFIED_FRESH_NONDEF) THEN ASM_REWRITE_TAC[ci_name;toConstantVal;const_value];
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIRec cv mi rp []`;
      `(w:num->constant_val->(kname->num)->V)i cv`]SOURCE_WF_CERTIFIED_FRESH_NONDEF) THEN ASM_REWRITE_TAC[ci_name;toConstantVal;const_value];
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIRec cv mi rp []`;
      `(w:num->constant_val->(kname->num)->V)i cv`]SOURCE_REDUCE_INVARIANT_NONAXIOM) THEN ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"];
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIRec cv mi rp []`;
      `(w:num->constant_val->(kname->num)->V)i cv`]SOURCE_STRUCTURE_LAWS_FRESH) THEN ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"];
    MATCH_MP_TAC SOURCE_BUILTIN_RECURSORS_BARE THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `~(cv_name cv=natZeroName)` ASSUME_TAC THENL
     [UNDISCH_TAC `~MEM(cv_name cv)source_reservedBasisNames` THEN REWRITE_TAC[SOURCE_RESERVED_BASIS_NAMES;MEM] THEN MESON_TAC[];ALL_TAC] THEN
    UNDISCH_TAC `source_natGuarded env` THEN REWRITE_TAC[SOURCE_NAT_GUARDED] THEN DISCH_THEN DISJ_CASES_TAC THENL
     [DISJ1_TAC THEN REWRITE_TAC[ENV_FIND;env_consts;find_const;ci_name;toConstantVal] THEN ASM_REWRITE_TAC[GSYM ENV_FIND];
      DISJ2_TAC THEN MATCH_MP_TAC SOURCE_NAT_LITERAL_GROWTH THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_FRESH THEN ASM_REWRITE_TAC[ci_name;toConstantVal]]]);;
let source_bare_rec_head_theorems=[
 "SOURCE_BUILTIN_RECURSORS_BARE",SOURCE_BUILTIN_RECURSORS_BARE;
 "SOURCE_BARE_REC_HEAD_STATE",SOURCE_BARE_REC_HEAD_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BARE REC HEAD VERIFIED] %s\n%!" name)source_bare_rec_head_theorems;;
