(* Full general-block eta flags remain tied to the live constructor and
   former metadata through the actual checked store sequence. *)
open Con_leche;;
open Source_resolution_eta_store;;
let SOURCE_BLOCK_PASS_STORED_ETA = prove
 (`!r fe p isRec q. source_storedEtaGuards(source_flattenEnv fe)(source_flattenEnv fe) /\
   source_checkBlockPass r fe p isRec=INR q ==>
   source_storedEtaGuards(source_flattenEnv(source_passEnv q))(source_flattenEnv(source_passEnv q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]SOURCE_BLOCK_PASS_FORMERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `env1:kenv` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `env_consts(source_flattenEnv(source_passEnv q))=env_consts env1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_FLATTEN_ENV;env_consts];ASM_MESON_TAC[SOURCE_SELF_ETA_SAME_CONSTS;SOURCE_ACCEPTED_FORMERS_STORED_ETA]]);;
let SOURCE_BLOCK_TABLES_STORED_ETA = prove
 (`!entries p fe out. source_storedEtaGuards(source_flattenEnv fe)(source_flattenEnv fe) /\ source_checkBlockTables p entries fe=INR out ==>
   source_storedEtaGuards(source_flattenEnv out)(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `env_consts(source_flattenEnv out)=env_consts(source_flattenEnv fe)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_FLATTEN_ENV;env_consts] THEN ASM_MESON_TAC[SOURCE_BLOCK_TABLES_CONSTANTS];
    ASM_MESON_TAC[SOURCE_SELF_ETA_SAME_CONSTS]]);;
let SOURCE_BLOCK_TAIL_STORED_ETA = prove
 (`!r block q result. source_storedEtaGuards(source_flattenEnv(source_passEnv q))(source_flattenEnv(source_passEnv q)) /\
   ALL(ALL(\c. Env_find(source_flattenEnv(source_passEnv q))(cv_name(FST c))=NONE))(source_passCtors q) /\
   source_checkBlockTail r block q=INR result ==> source_storedEtaGuards(source_flattenEnv result)(source_flattenEnv result)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_TAIL_RUN;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  (fun ((asl,w)as goal)->
   let args th=let f,xs=strip_comb(fst(dest_eq(concl th))) in
    if fst(dest_const f)="source_checkBlockTables" then xs else failwith "table run" in
   let ts=args(List.find(fun th->can args th)(List.map snd asl)) in
   MATCH_MP_TAC(SPECL[List.nth ts 1;List.nth ts 0;List.nth ts 2;`result:source_full_env`]SOURCE_BLOCK_TABLES_STORED_ETA)goal) THEN
  ASM_REWRITE_TAC[SOURCE_FULL_ETA_SET_CONSTS] THEN
  (fun ((asl,w)as goal)->
   let args th=let f,xs=strip_comb(fst(dest_eq(concl th))) in
    if fst(dest_const f)="source_genRecCheck" then xs else failwith "generator run" in
   let ra=args(List.find(fun th->can args th)(List.map snd asl)) in
   let ca=snd(strip_comb(rand w)) in
   MATCH_MP_TAC(SPECL(ra@[List.nth ca 3;List.nth ca 2])SOURCE_GEN_REC_STORED_ETA)goal) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_STORED_ETA_GROW THEN
  EXISTS_TAC `source_flattenEnv(source_passEnv q)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_CTORS_LOOKUP_GROWTH THEN ASM_REWRITE_TAC[SOURCE_LOOKUP_GROWTH];
    MATCH_MP_TAC SOURCE_BLOCK_CTORS_STORED_ETA THEN ASM_REWRITE_TAC[]]);;
let SOURCE_GENERAL_BLOCK_STORED_ETA = prove
 (`!r fe block p result. source_storedEtaGuards(source_flattenEnv fe)(source_flattenEnv fe) /\ source_checkBlock r fe block p=INR result ==>
   source_storedEtaGuards(source_flattenEnv result)(source_flattenEnv result)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_RUN] THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL[`r:source_calls`;`block:constant_info list`;`q:source_block_pass`;`result:source_full_env`]SOURCE_BLOCK_TAIL_STORED_ETA) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]SOURCE_BLOCK_PASS_STORED_ETA) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]SOURCE_BLOCK_PASS_CTOR_FRESH) THEN ASM_REWRITE_TAC[]]);;
let source_resolution_eta_block_theorems=[
 "SOURCE_BLOCK_PASS_STORED_ETA",SOURCE_BLOCK_PASS_STORED_ETA;
 "SOURCE_BLOCK_TABLES_STORED_ETA",SOURCE_BLOCK_TABLES_STORED_ETA;
 "SOURCE_BLOCK_TAIL_STORED_ETA",SOURCE_BLOCK_TAIL_STORED_ETA;
 "SOURCE_GENERAL_BLOCK_STORED_ETA",SOURCE_GENERAL_BLOCK_STORED_ETA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION ETA BLOCK VERIFIED] %s\n%!" name)source_resolution_eta_block_theorems;;
