(* Exact whole-table block installation preserves declaration syntax scopes.
   These facts use successful source guards, independent of semantic models. *)
open Con_leche;;
open Source_block_decl_scope;;
open Source_rec_scope;;
open Source_block_iota_install;;
let SOURCE_FULL_DECL_SET_CONSTS = prove
 (`!env fe. source_envScoped(source_flattenEnv(source_fullSetConsts(env_consts env)fe)) <=> source_envScoped env`,
  REWRITE_TAC[SOURCE_ENV_SCOPED;ENV_FIND;SOURCE_FLATTEN_SET_CONSTS;env_consts]);;
let SOURCE_BLOCK_PASS_DECL_SCOPE = prove
 (`!r fe p isRec q. source_envScoped(source_flattenEnv fe) /\ source_checkBlockPass r fe p isRec=INR q ==>
   source_envScoped(source_flattenEnv(source_passEnv q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?env1. source_checkBlockInds r(source_flattenEnv fe)p isRec=INR(env1,source_passFormers q,source_passShape q) /\
   source_fullConsts(source_passEnv q)=env_consts env1`(X_CHOOSE_THEN `env1:kenv` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_PASS_FORMERS];ALL_TAC] THEN
  SUBGOAL_THEN `env_consts(source_flattenEnv(source_passEnv q))=env_consts env1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_FLATTEN_ENV;env_consts];ASM_MESON_TAC[SOURCE_SCOPE_SAME_CONSTS;SOURCE_CHECK_BLOCK_INDS_DECL_SCOPE]]);;
let SOURCE_BLOCK_PASS_CTOR_SCOPE = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   ALL(ALL(\c. source_closedWithParams(cv_lparams(FST c))(cv_type(FST c))))(source_passCtors q)`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_PASS;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[SOURCE_PASS_CTORS] THEN
  ASM_MESON_TAC[SOURCE_BLOCK_CTORS_DECL_SCOPE]);;
let SOURCE_BLOCK_TABLES_DECL_SCOPE = prove
 (`!entries p fe out. source_envScoped(source_flattenEnv fe) /\ source_checkBlockTables p entries fe=INR out ==>
   source_envScoped(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `env_consts(source_flattenEnv out)=env_consts(source_flattenEnv fe)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_FLATTEN_ENV;env_consts] THEN ASM_MESON_TAC[SOURCE_BLOCK_TABLES_CONSTANTS];
    ASM_MESON_TAC[SOURCE_SCOPE_SAME_CONSTS]]);;
let SOURCE_BLOCK_TAIL_DECL_SCOPE = prove
 (`!r block q result. source_envScoped(source_flattenEnv(source_passEnv q)) /\
   ALL(ALL(\c. source_closedWithParams(cv_lparams(FST c))(cv_type(FST c))))(source_passCtors q) /\
   source_checkBlockTail r block q=INR result ==> source_envScoped(source_flattenEnv result)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_TAIL_RUN;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  (fun ((asl,w)as goal)->
   let args name th=let f,xs=strip_comb(fst(dest_eq(concl th))) in
    if fst(dest_const f)=name then xs else failwith "table run" in
   let ts=args "source_checkBlockTables"(List.find(fun th->can(args "source_checkBlockTables")th)(List.map snd asl)) in
   MATCH_MP_TAC(SPECL[List.nth ts 1;List.nth ts 0;List.nth ts 2;`result:source_full_env`]SOURCE_BLOCK_TABLES_DECL_SCOPE)goal) THEN
  ASM_REWRITE_TAC[SOURCE_FULL_DECL_SET_CONSTS] THEN
  (fun ((asl,w)as goal)->
   let args th=let f,xs=strip_comb(fst(dest_eq(concl th))) in
    if fst(dest_const f)="source_genRecCheck" then xs else failwith "generator run" in
   let ra=args(List.find(fun th->can args th)(List.map snd asl)) in
   let ca=snd(strip_comb(rand w)) in
   MATCH_MP_TAC(SPECL(ra@[List.nth ca 3;List.nth ca 0;List.nth ca 2;List.nth ca 4])SOURCE_GEN_REC_INSTALLED_SCOPED)goal) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_INSTALL_BLOCK_CTORS_DECL_SCOPE THEN ASM_REWRITE_TAC[]);;
let SOURCE_GENERAL_BLOCK_DECL_SCOPE = prove
 (`!r fe block p result. source_envScoped(source_flattenEnv fe) /\ source_checkBlock r fe block p=INR result ==>
   source_envScoped(source_flattenEnv result)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_RUN] THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL[`r:source_calls`;`block:constant_info list`;`q:source_block_pass`;`result:source_full_env`]SOURCE_BLOCK_TAIL_DECL_SCOPE) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]SOURCE_BLOCK_PASS_DECL_SCOPE) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]SOURCE_BLOCK_PASS_CTOR_SCOPE) THEN ASM_REWRITE_TAC[]]);;
let source_block_scope_install_theorems=[
 "SOURCE_FULL_DECL_SET_CONSTS",SOURCE_FULL_DECL_SET_CONSTS;
 "SOURCE_BLOCK_PASS_DECL_SCOPE",SOURCE_BLOCK_PASS_DECL_SCOPE;
 "SOURCE_BLOCK_PASS_CTOR_SCOPE",SOURCE_BLOCK_PASS_CTOR_SCOPE;
 "SOURCE_BLOCK_TABLES_DECL_SCOPE",SOURCE_BLOCK_TABLES_DECL_SCOPE;
 "SOURCE_BLOCK_TAIL_DECL_SCOPE",SOURCE_BLOCK_TAIL_DECL_SCOPE;
 "SOURCE_GENERAL_BLOCK_DECL_SCOPE",SOURCE_GENERAL_BLOCK_DECL_SCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK SCOPE INSTALL VERIFIED] %s\n%!" name)source_block_scope_install_theorems;;
