(* Basis and general block execution preserve the concrete K metadata
   invariant, independently of semantic soundness of recursive services. *)
open Con_leche;;
open Source_block_iota_scopes;;
open Source_k_capability_state;;
open Source_basis_stage;;
open Source_basis_syntax;;
open Source_block_formers;;
open Source_block_scope_install;;
open Source_block_pass;;
open Source_block_pass_records;;
open Source_block_tail;;
open Source_block_iota_install;;
open Source_table_records;;
let SOURCE_K_SHAPE_BASIS_CONSTANTS = prove
 (`!kind. ALL source_constantKShape(source_basisDeclarations kind)`,
  MATCH_MP_TAC basis_kind_INDUCT THEN
  REWRITE_TAC[SOURCE_BASIS_DECLARATIONS;ALL;eqCI;e_reflRaw;e_recRaw;n_natRaw;n_zeroRaw;n_succRaw;n_recRaw;
    emptyCI;falseCI;z_emptyRec;z_falseRec;z_recRaw;q_raw;q_mkRaw;q_liftRaw;q_indRaw;q_soundRaw;
    SOURCE_CONSTANT_K_OTHER;SOURCE_CONSTANT_K_FORMER;caps_ruleK;caps_ctors;LENGTH;GSYM ONE]);;
let SOURCE_K_SHAPE_BASIS_FOLD = prove
 (`!ds env. ALL source_constantKShape ds /\ source_kShapeState env ==>
   source_kShapeState(source_basisInstalled ds env)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ALL;SOURCE_BASIS_INSTALLED] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[n_add] THEN MATCH_MP_TAC SOURCE_K_SHAPE_CONS THEN ASM_REWRITE_TAC[]);;
let SOURCE_K_SHAPE_BASIS = prove
 (`!env kind out. source_kShapeState env /\ source_checkBasis env kind=INR out ==> source_kShapeState out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BASIS_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_K_SHAPE_BASIS_FOLD THEN ASM_REWRITE_TAC[SOURCE_K_SHAPE_BASIS_CONSTANTS]);;
let SOURCE_K_SHAPE_FULL_SET_CONSTS = prove
 (`!env fe. source_kShapeState(source_flattenEnv(source_fullSetConsts(env_consts env)fe)) <=> source_kShapeState env`,
  REWRITE_TAC[SOURCE_K_SHAPE_STATE;ENV_FIND;SOURCE_FLATTEN_SET_CONSTS;env_consts]);;
let SOURCE_K_SHAPE_CHECKED_INDS = prove
 (`!r env p isRec out cvs p1. source_kShapeState env /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==> source_kShapeState out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_checkBlockInds r env p isRec=INR(out,cvs,p1)` THEN
  REWRITE_TAC[SOURCE_BLOCK_INDS_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_K_SHAPE_INSTALL_INDS THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_K_SHAPE_BLOCK_PASS = prove
 (`!r fe p isRec q. source_kShapeState(source_flattenEnv fe) /\ source_checkBlockPass r fe p isRec=INR q ==>
   source_kShapeState(source_flattenEnv(source_passEnv q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?env1. source_checkBlockInds r(source_flattenEnv fe)p isRec=INR(env1,source_passFormers q,source_passShape q) /\
   source_fullConsts(source_passEnv q)=env_consts env1`(X_CHOOSE_THEN `env1:kenv` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_PASS_FORMERS];ALL_TAC] THEN
  SUBGOAL_THEN `env_consts(source_flattenEnv(source_passEnv q))=env_consts env1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_FLATTEN_ENV;env_consts];ASM_MESON_TAC[SOURCE_K_SHAPE_SAME_CONSTS;SOURCE_K_SHAPE_CHECKED_INDS]]);;
let SOURCE_K_SHAPE_BLOCK_TABLES = prove
 (`!entries p fe out. source_kShapeState(source_flattenEnv fe) /\ source_checkBlockTables p entries fe=INR out ==>
   source_kShapeState(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `env_consts(source_flattenEnv out)=env_consts(source_flattenEnv fe)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_FLATTEN_ENV;env_consts] THEN ASM_MESON_TAC[SOURCE_BLOCK_TABLES_CONSTANTS];
    ASM_MESON_TAC[SOURCE_K_SHAPE_SAME_CONSTS]]);;
let SOURCE_K_SHAPE_BLOCK_TAIL = prove
 (`!r block q result. source_kShapeState(source_flattenEnv(source_passEnv q)) /\
   source_checkBlockTail r block q=INR result ==> source_kShapeState(source_flattenEnv result)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_TAIL_RUN;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  (fun ((asl,w)as goal)->
   let args name th=let f,xs=strip_comb(fst(dest_eq(concl th))) in
    if fst(dest_const f)=name then xs else failwith "table run" in
   let ts=args "source_checkBlockTables"(List.find(fun th->can(args "source_checkBlockTables")th)(List.map snd asl)) in
   MATCH_MP_TAC(SPECL[List.nth ts 1;List.nth ts 0;List.nth ts 2;`result:source_full_env`]SOURCE_K_SHAPE_BLOCK_TABLES)goal) THEN
  ASM_REWRITE_TAC[SOURCE_K_SHAPE_FULL_SET_CONSTS] THEN
  MATCH_MP_TAC SOURCE_K_SHAPE_INSTALL_RECS THEN MATCH_MP_TAC SOURCE_K_SHAPE_INSTALL_CTORS THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_K_SHAPE_GENERAL_BLOCK = prove
 (`!r fe block p result. source_kShapeState(source_flattenEnv fe) /\ source_checkBlock r fe block p=INR result ==>
   source_kShapeState(source_flattenEnv result)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_RUN] THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL[`r:source_calls`;`block:constant_info list`;`q:source_block_pass`;`result:source_full_env`]SOURCE_K_SHAPE_BLOCK_TAIL) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]SOURCE_K_SHAPE_BLOCK_PASS) THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;
let source_k_capability_install_theorems=[
 "SOURCE_K_SHAPE_BASIS_CONSTANTS",SOURCE_K_SHAPE_BASIS_CONSTANTS;
 "SOURCE_K_SHAPE_BASIS_FOLD",SOURCE_K_SHAPE_BASIS_FOLD;
 "SOURCE_K_SHAPE_BASIS",SOURCE_K_SHAPE_BASIS;
 "SOURCE_K_SHAPE_FULL_SET_CONSTS",SOURCE_K_SHAPE_FULL_SET_CONSTS;
 "SOURCE_K_SHAPE_CHECKED_INDS",SOURCE_K_SHAPE_CHECKED_INDS;
 "SOURCE_K_SHAPE_BLOCK_PASS",SOURCE_K_SHAPE_BLOCK_PASS;
 "SOURCE_K_SHAPE_BLOCK_TABLES",SOURCE_K_SHAPE_BLOCK_TABLES;
 "SOURCE_K_SHAPE_BLOCK_TAIL",SOURCE_K_SHAPE_BLOCK_TAIL;
 "SOURCE_K_SHAPE_GENERAL_BLOCK",SOURCE_K_SHAPE_GENERAL_BLOCK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE K CAPABILITY INSTALL VERIFIED] %s\n%!" name)source_k_capability_install_theorems;;
