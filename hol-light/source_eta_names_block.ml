(* Exact accepted block passes establish constructor-name support before
   generated recursor and projection-table installation. *)
open Con_leche;;
open Source_eta_names_accepted;;
open Source_eta_names_tail;;
let SOURCE_BLOCK_PASS_CTOR_RUN = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   ?env. source_checkBlockInds r(source_flattenEnv fe)p isRec=INR(env,source_passFormers q,source_passShape q) /\
    source_flattenEnv(source_passEnv q)=env /\
    source_checkBlockCtors r env env(source_passShape q)
     (source_zip(source_bs_members(source_passShape q))(source_passFormers q))=INR(source_passCtors q,source_passSorts q)`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_PASS;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `source_flattenEnv(source_fullSetConsts(env_consts(FST(x:kenv#constant_val list#source_block_shape)))fe)=FST x` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_REFINEMENT THEN ASM_MESON_TAC[SOURCE_BLOCK_INDS_TABLES;PAIR];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_PASS_FORMERS;SOURCE_PASS_SHAPE;SOURCE_PASS_ENV;SOURCE_PASS_CTORS;SOURCE_PASS_SORTS] THEN
  EXISTS_TAC `FST(x:kenv#constant_val list#source_block_shape)` THEN ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[PAIR]);;
let SOURCE_BLOCK_PASS_ETA_NAMES = prove
 (`!r fe p isRec q. source_etaNames(source_flattenEnv fe)(source_flattenEnv fe) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_checkBlockPass r fe p isRec=INR q ==>
   source_etaNames
    (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))
    (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]SOURCE_BLOCK_PASS_CTOR_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `env:kenv` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_passCtors q=MAP source_ms_ctors(source_bs_members(source_passShape q))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_BLOCK_CTORS_FLAT;GSYM SOURCE_BLOCK_ALL_CTORS] THEN
  MATCH_MP_TAC SOURCE_ACCEPTED_CTORS_ETA_NAMES THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`source_flattenEnv fe`;`p:source_block_shape`;`isRec:bool`;
    `env:kenv`;`source_passFormers q`;`source_passShape q`;`r:source_calls`;`source_passCtors q`;`source_passSorts q`] THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_BLOCK_TAIL_ETA_NAMES = prove
 (`!r block q result.
   source_etaNames
    (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))
    (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))) /\
   source_checkBlockTail r block q=INR result ==> source_etaNames(source_flattenEnv result)(source_flattenEnv result)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_TAIL_RUN;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  (fun ((asl,w)as goal)->
   let args th=let f,xs=strip_comb(fst(dest_eq(concl th))) in
    if fst(dest_const f)="source_checkBlockTables" then xs else failwith "table run" in
   let ts=args(List.find(fun th->can args th)(List.map snd asl)) in
   MATCH_MP_TAC(SPECL[List.nth ts 1;List.nth ts 0;List.nth ts 2;`result:source_full_env`]SOURCE_BLOCK_TABLES_ETA_NAMES)goal) THEN
  ASM_REWRITE_TAC[SOURCE_FULL_ETA_NAMES_SET_CONSTS] THEN
  (fun ((asl,w)as goal)->
   let args th=let f,xs=strip_comb(fst(dest_eq(concl th))) in
    if fst(dest_const f)="source_genRecCheck" then xs else failwith "generator run" in
   let ra=args(List.find(fun th->can args th)(List.map snd asl)) in
   let ca=snd(strip_comb(rand w)) in
   MATCH_MP_TAC(SPECL(ra@[List.nth ca 3;List.nth ca 2])SOURCE_GEN_REC_ETA_NAMES)goal) THEN ASM_REWRITE_TAC[]);;
let SOURCE_GENERAL_BLOCK_ETA_NAMES = prove
 (`!r fe block p result. source_etaNames(source_flattenEnv fe)(source_flattenEnv fe) /\ source_checkBlock r fe block p=INR result ==>
   source_etaNames(source_flattenEnv result)(source_flattenEnv result)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_RUN] THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL[`r:source_calls`;`block:constant_info list`;`q:source_block_pass`;`result:source_full_env`]SOURCE_BLOCK_TAIL_ETA_NAMES) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]SOURCE_BLOCK_PASS_ETA_NAMES) THEN ASM_REWRITE_TAC[]);;
let source_eta_names_block_theorems=[
 "SOURCE_BLOCK_PASS_CTOR_RUN",SOURCE_BLOCK_PASS_CTOR_RUN;
 "SOURCE_BLOCK_PASS_ETA_NAMES",SOURCE_BLOCK_PASS_ETA_NAMES;
 "SOURCE_BLOCK_TAIL_ETA_NAMES",SOURCE_BLOCK_TAIL_ETA_NAMES;
 "SOURCE_GENERAL_BLOCK_ETA_NAMES",SOURCE_GENERAL_BLOCK_ETA_NAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ETA NAMES BLOCK VERIFIED] %s\n%!" name)source_eta_names_block_theorems;;
