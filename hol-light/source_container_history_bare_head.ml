(* Exact empty-rule recursor installation preserves the constructed
   history state, including arbitrary prior generated recursors. *)
open Con_leche;;
open Source_former_fold;;
open Source_major;;
open Source_value_scope;;
open Source_nat_retained;;
open Source_nat_wf_retained;;
open Source_reduce_persistence;;
open Source_structure_invariant;;
open Source_nat_availability;;
open Source_nat_growth;;

open Source_builtin_transfer;;
open Source_rec_value_model;;
open Source_container_history_state;;
open Source_container_history_fresh;;
open Source_bare_runtime_iota_shape;;
open Source_eta_build_fresh_noneta;;
let SOURCE_CONTAINER_HISTORY_BARE_REC_HEAD = prove
 (`!S env cval w i cv rest mi rp.
   SetTheory S /\ source_containerHistoryState S cval env /\ source_formersFresh env(CONS cv rest) /\
   source_formersReady S env cval w i(CONS cv rest) /\ source_closedWithParams(cv_lparams cv)(cv_type cv) /\ rp<=mi+1 ==>
   source_containerHistoryState S(extend_cval(cv_name cv)(w i cv)cval)
     (MK_env(CONS(CIRec cv mi rp [])(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_find env(cv_name cv)=NONE /\ ~MEM(cv_name cv)source_reservedBasisNames` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FORMERS_FRESH;ALL;SOURCE_FORMERS_READY];ALL_TAC] THEN
  UNDISCH_TAC `source_containerHistoryState S cval env` THEN REWRITE_TAC[SOURCE_CONTAINER_HISTORY_STATE] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_STATE] THEN REPEAT CONJ_TAC THENL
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
    SUBGOAL_THEN `~(cv_name cv=natZeroName)` ASSUME_TAC THENL
     [UNDISCH_TAC `~MEM(cv_name cv)source_reservedBasisNames` THEN REWRITE_TAC[SOURCE_RESERVED_BASIS_NAMES;MEM] THEN MESON_TAC[];ALL_TAC] THEN
    UNDISCH_TAC `source_natGuarded env` THEN REWRITE_TAC[SOURCE_NAT_GUARDED] THEN DISCH_THEN DISJ_CASES_TAC THENL
     [DISJ1_TAC THEN REWRITE_TAC[ENV_FIND;env_consts;find_const;ci_name;toConstantVal] THEN ASM_REWRITE_TAC[GSYM ENV_FIND];
      DISJ2_TAC THEN MATCH_MP_TAC SOURCE_NAT_LITERAL_GROWTH THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_FRESH THEN ASM_REWRITE_TAC[ci_name;toConstantVal]];
    MATCH_MP_TAC SOURCE_BARE_HEAD_RUNTIME_IOTA_SHAPE THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIRec cv mi rp []`;
      `(w:num->constant_val->(kname->num)->V)i cv`]SOURCE_ETA_BUILD_VALUES_FRESH_NONETA) THEN
    ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"];
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIRec cv mi rp []`;
      `(w:num->constant_val->(kname->num)->V)i cv`]SOURCE_CONTAINER_RECURSOR_HISTORY_FRESH) THEN
    ASM_REWRITE_TAC[ci_name;toConstantVal;injectivity "constant_info"] THEN MESON_TAC[]]);;
let source_container_history_bare_head_theorems=["SOURCE_CONTAINER_HISTORY_BARE_REC_HEAD",SOURCE_CONTAINER_HISTORY_BARE_REC_HEAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE HISTORY BARE HEAD VERIFIED] %s\n%!" name)source_container_history_bare_head_theorems;;
