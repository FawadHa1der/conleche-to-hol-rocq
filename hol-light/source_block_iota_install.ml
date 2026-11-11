(* The complete general-block path derives stored iota scopes without a
   semantic callback: former pass, target guards, recursor install, tables. *)
open Con_leche;;
open Source_block_iota_scopes;;
let SOURCE_FULL_IOTA_SET_CONSTS = prove
 (`!env fe. source_iotaScoped(source_flattenEnv(source_fullSetConsts(env_consts env)fe)) <=> source_iotaScoped env`,
  REWRITE_TAC[SOURCE_IOTA_SCOPED;SOURCE_RULES_SCOPED;SOURCE_RULE_RHS_SCOPED;ENV_FIND;
   SOURCE_FLATTEN_SET_CONSTS;env_consts]);;
let SOURCE_BLOCK_TAIL_IOTA_SCOPE = prove
 (`!r block q result. source_iotaScoped(source_flattenEnv(source_passEnv q)) /\
   ALL(source_majorParamScope(source_bs_nP(source_passShape q)))(source_passClasses q) /\
   source_checkBlockTail r block q=INR result ==> source_iotaScoped(source_flattenEnv result)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_TAIL_RUN;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  (fun ((asl,w)as goal)->
   let args th=let f,xs=strip_comb(fst(dest_eq(concl th))) in
    if fst(dest_const f)="source_checkBlockTables" then xs else failwith "table run" in
   let ts=args(List.find(fun th->can args th)(List.map snd asl)) in
   MATCH_MP_TAC(SPECL[List.nth ts 1;List.nth ts 0;List.nth ts 2;`result:source_full_env`]SOURCE_BLOCK_TABLES_IOTA_SCOPE)goal) THEN
  ASM_REWRITE_TAC[SOURCE_FULL_IOTA_SET_CONSTS] THEN
  (fun ((asl,w)as goal)->
   let args th=let f,xs=strip_comb(fst(dest_eq(concl th))) in
    if fst(dest_const f)="source_genRecCheck" then xs else failwith "generator run" in
   let ra=args(List.find(fun th->can args th)(List.map snd asl)) in
   let ca=snd(strip_comb(rand w)) in
   MATCH_MP_TAC(SPECL(ra@[List.nth ca 3;List.nth ca 0;List.nth ca 4])SOURCE_GEN_REC_IOTA_SCOPE)goal) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BLOCK_CTORS_IOTA_SCOPE]);;
let SOURCE_GENERAL_BLOCK_IOTA_SCOPE = prove
 (`!r fe block p result. source_iotaScoped(source_flattenEnv fe) /\ source_checkBlock r fe block p=INR result ==>
   source_iotaScoped(source_flattenEnv result)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_RUN] THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL[`r:source_calls`;`block:constant_info list`;`q:source_block_pass`;`result:source_full_env`]SOURCE_BLOCK_TAIL_IOTA_SCOPE) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]SOURCE_BLOCK_PASS_IOTA_SCOPE) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]SOURCE_BLOCK_PASS_CLASS_SCOPE) THEN ASM_REWRITE_TAC[]]);;
let source_block_iota_install_theorems=[
 "SOURCE_FULL_IOTA_SET_CONSTS",SOURCE_FULL_IOTA_SET_CONSTS;
 "SOURCE_BLOCK_TAIL_IOTA_SCOPE",SOURCE_BLOCK_TAIL_IOTA_SCOPE;
 "SOURCE_GENERAL_BLOCK_IOTA_SCOPE",SOURCE_GENERAL_BLOCK_IOTA_SCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK IOTA INSTALL VERIFIED] %s\n%!" name)source_block_iota_install_theorems;;
