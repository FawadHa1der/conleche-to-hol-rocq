(* Basis records and actual general block checking preserve the
   semantic meaning of stored non-propositional universe guards. *)
open Con_leche;;
open Source_block_iota_scopes;;
open Source_sort_capability_state;;
open Source_basis_stage;;
open Source_basis_syntax;;
open Source_block_formers;;
open Source_block_shape;;
open Source_block_scope_install;;
open Source_block_pass;;
open Source_block_pass_records;;
open Source_block_tail;;
open Source_block_iota_install;;
open Source_table_records;;
open Source_former_sort_guard;;
open Source_former_results;;
open Source_ctor_eta_origins;;
open Source_canonical_context;;
open Source_parameters;;
open Source_container_instance_telescope;;
open Level_compare;;
open Level_zeroness;;
open Source_iota;;
let SOURCE_SORT_GUARD_CANONICAL = prove
 (`!cv caps. source_levelParams(cv_lparams cv)(source_formerSort cv) /\
   caps_sortZ caps=uc_zeroness(source_formerSort cv) ==>
   source_constantSortGuard(CIIndAll cv caps)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CONSTANT_SORT_FORMER] THEN
  MAP_EVERY X_GEN_TAC[`us:klevel list`;`phi:kname->num`] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_formerSort cv`;`cv_lparams cv`;`us:klevel list`]UC_SUBST_PW_NEVER_SOUND) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_CAPS_NEVER_ZERO];
    ASM_SIMP_TAC[SOURCE_LEVEL_SUBST_LEGACY;LEVEL_EVAL_SUBST]]);;
let SOURCE_SORT_GUARD_BASIS_CONSTANTS = prove
 (`!kind. ALL source_constantSortGuard(source_basisDeclarations kind)`,
  MATCH_MP_TAC basis_kind_INDUCT THEN
  REWRITE_TAC[SOURCE_BASIS_DECLARATIONS;ALL;eqCI;e_reflRaw;e_recRaw;n_natRaw;n_zeroRaw;n_succRaw;n_recRaw;
    emptyCI;falseCI;z_emptyRec;z_falseRec;z_recRaw;q_raw;q_mkRaw;q_liftRaw;q_indRaw;q_soundRaw;SOURCE_CONSTANT_SORT_OTHER] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC SOURCE_SORT_GUARD_CANONICAL THEN
  REWRITE_TAC[SOURCE_FORMER_SORT;cv_type;cv_lparams;caps_sortZ;eqType;q_type;q_u;
    SOURCE_PI_BINDERS;FST;SND;SOURCE_LEVEL_PARAMS;MEM;UC_ZERONESS]);;
let SOURCE_SORT_GUARD_BASIS_FOLD = prove
 (`!ds env. ALL source_constantSortGuard ds /\ source_sortGuardState env ==>
   source_sortGuardState(source_basisInstalled ds env)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ALL;SOURCE_BASIS_INSTALLED] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[n_add] THEN MATCH_MP_TAC SOURCE_SORT_GUARD_CONS THEN ASM_REWRITE_TAC[]);;
let SOURCE_SORT_GUARD_BASIS = prove
 (`!env kind out. source_sortGuardState env /\ source_checkBasis env kind=INR out ==> source_sortGuardState out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BASIS_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_SORT_GUARD_BASIS_FOLD THEN ASM_REWRITE_TAC[SOURCE_SORT_GUARD_BASIS_CONSTANTS]);;
let SOURCE_SORT_GUARD_FULL_SET_CONSTS = prove
 (`!env fe. source_sortGuardState(source_flattenEnv(source_fullSetConsts(env_consts env)fe)) <=> source_sortGuardState env`,
  REWRITE_TAC[SOURCE_SORT_GUARD_STATE;ENV_FIND;SOURCE_FLATTEN_SET_CONSTS;env_consts]);;
let SOURCE_SORT_GUARD_CHECKED_INDS = prove
 (`!r env p isRec out cvs p1. source_sortGuardState env /\ source_nameNodup(source_memberNames p) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==> source_sortGuardState out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `cvs:constant_val list`;`p1:source_block_shape`]SOURCE_BLOCK_INDS_NAMES)
    (ASSUME `source_checkBlockInds r env p isRec=INR(out,cvs,p1)`)) THEN
  SUBGOAL_THEN `out=source_consBlockInds p1 isRec cvs 0 env` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_SORT_GUARD_STATE;SOURCE_CONSTANT_SORT_GUARD] THEN
  MAP_EVERY X_GEN_TAC[`n:kname`;`ci:constant_info`] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC[`cv:constant_val`;`caps:ind_caps`] THEN DISCH_THEN SUBST_ALL_TAC THEN
  MAP_EVERY X_GEN_TAC[`us:klevel list`;`phi:kname->num`] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`cvs:constant_val list`;`p1:source_block_shape`;`isRec:bool`;`0`;`env:kenv`;`n:kname`;
    `cv:constant_val`;`caps:ind_caps`]SOURCE_FORMERS_LOOKUP_ORIGIN) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [ASM_REWRITE_TAC[];
    ACCEPT_TAC(REWRITE_RULE[ASSUME `out=source_consBlockInds p1 isRec cvs 0 env`]
      (ASSUME `Env_find out n=SOME(CIIndAll cv caps)`))];ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THENL
   [MATCH_MP_TAC SOURCE_SORT_GUARD_LOOKUP THEN MAP_EVERY EXISTS_TAC[`env:kenv`;`n:kname`;`caps:ind_caps`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_memberNames p1)j=SOME n` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`cvs:constant_val list`;`cv_name:constant_val->kname`;`j:num`]SOURCE_NTH_OPTION_MAP) THEN
    ASM_REWRITE_TAC[SOURCE_OPTION_MAP];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `cvs:constant_val list`;`p1:source_block_shape`;`j:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
    `us:klevel list`]SOURCE_ACCEPTED_FORMER_NEVER_PROP_LEVEL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;MESON_TAC[]]);;
let SOURCE_SORT_GUARD_BLOCK_PASS = prove
 (`!r fe p isRec q. source_sortGuardState(source_flattenEnv fe) /\ source_nameNodup(source_memberNames p) /\ source_checkBlockPass r fe p isRec=INR q ==>
   source_sortGuardState(source_flattenEnv(source_passEnv q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?env1. source_checkBlockInds r(source_flattenEnv fe)p isRec=INR(env1,source_passFormers q,source_passShape q) /\
   source_fullConsts(source_passEnv q)=env_consts env1`(X_CHOOSE_THEN `env1:kenv` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_PASS_FORMERS];ALL_TAC] THEN
  SUBGOAL_THEN `env_consts(source_flattenEnv(source_passEnv q))=env_consts env1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_FLATTEN_ENV;env_consts];ASM_MESON_TAC[SOURCE_SORT_GUARD_SAME_CONSTS;SOURCE_SORT_GUARD_CHECKED_INDS]]);;
let SOURCE_SORT_GUARD_BLOCK_TABLES = prove
 (`!entries p fe out. source_sortGuardState(source_flattenEnv fe) /\ source_checkBlockTables p entries fe=INR out ==>
   source_sortGuardState(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `env_consts(source_flattenEnv out)=env_consts(source_flattenEnv fe)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_FLATTEN_ENV;env_consts] THEN ASM_MESON_TAC[SOURCE_BLOCK_TABLES_CONSTANTS];
    ASM_MESON_TAC[SOURCE_SORT_GUARD_SAME_CONSTS]]);;
let SOURCE_SORT_GUARD_BLOCK_TAIL = prove
 (`!r block q result. source_sortGuardState(source_flattenEnv(source_passEnv q)) /\
   source_checkBlockTail r block q=INR result ==> source_sortGuardState(source_flattenEnv result)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_TAIL_RUN;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  (fun ((asl,w)as goal)->
   let args name th=let f,xs=strip_comb(fst(dest_eq(concl th))) in
    if fst(dest_const f)=name then xs else failwith "table run" in
   let ts=args "source_checkBlockTables"(List.find(fun th->can(args "source_checkBlockTables")th)(List.map snd asl)) in
   MATCH_MP_TAC(SPECL[List.nth ts 1;List.nth ts 0;List.nth ts 2;`result:source_full_env`]SOURCE_SORT_GUARD_BLOCK_TABLES)goal) THEN
  ASM_REWRITE_TAC[SOURCE_SORT_GUARD_FULL_SET_CONSTS] THEN
  MATCH_MP_TAC SOURCE_SORT_GUARD_INSTALL_RECS THEN MATCH_MP_TAC SOURCE_SORT_GUARD_INSTALL_CTORS THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_SORT_GUARD_GENERAL_BLOCK = prove
 (`!r fe block p result. source_sortGuardState(source_flattenEnv fe) /\ source_checkBlock r fe block p=INR result ==>
   source_sortGuardState(source_flattenEnv result)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_RUN] THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL[`r:source_calls`;`block:constant_info list`;`q:source_block_pass`;`result:source_full_env`]SOURCE_SORT_GUARD_BLOCK_TAIL) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]SOURCE_SORT_GUARD_BLOCK_PASS) THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;
let source_sort_capability_install_theorems=[
 "SOURCE_SORT_GUARD_CANONICAL",SOURCE_SORT_GUARD_CANONICAL;
 "SOURCE_SORT_GUARD_BASIS_CONSTANTS",SOURCE_SORT_GUARD_BASIS_CONSTANTS;
 "SOURCE_SORT_GUARD_BASIS_FOLD",SOURCE_SORT_GUARD_BASIS_FOLD;
 "SOURCE_SORT_GUARD_BASIS",SOURCE_SORT_GUARD_BASIS;
 "SOURCE_SORT_GUARD_FULL_SET_CONSTS",SOURCE_SORT_GUARD_FULL_SET_CONSTS;
 "SOURCE_SORT_GUARD_CHECKED_INDS",SOURCE_SORT_GUARD_CHECKED_INDS;
 "SOURCE_SORT_GUARD_BLOCK_PASS",SOURCE_SORT_GUARD_BLOCK_PASS;
 "SOURCE_SORT_GUARD_BLOCK_TABLES",SOURCE_SORT_GUARD_BLOCK_TABLES;
 "SOURCE_SORT_GUARD_BLOCK_TAIL",SOURCE_SORT_GUARD_BLOCK_TAIL;
 "SOURCE_SORT_GUARD_GENERAL_BLOCK",SOURCE_SORT_GUARD_GENERAL_BLOCK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SORT CAPABILITY INSTALL VERIFIED] %s\n%!" name)source_sort_capability_install_theorems;;
