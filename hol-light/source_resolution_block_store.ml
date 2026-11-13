(* Full general-block installation preserves the raw references checked by
   source guards: former pass, constructors, generated rules and whole tables. *)
open Con_leche;;
open Source_resolution_rec_store;;
let SOURCE_NAMES_SAME_CONSTS = prove
 (`!env out. env_consts env=env_consts out ==> source_namesGrow env out`,
  REWRITE_TAC[SOURCE_NAMES_GROW;SOURCE_RESOLVED;ENV_FIND] THEN MESON_TAC[]);;
let SOURCE_STORED_SAME_CONSTS = prove
 (`!support env out. env_consts env=env_consts out ==>
   (source_storedResolved support env <=> source_storedResolved support out)`,
  REWRITE_TAC[SOURCE_STORED_RESOLVED] THEN MESON_TAC[]);;
let SOURCE_SELF_STORED_SAME_CONSTS = prove
 (`!env out. env_consts env=env_consts out ==> (source_storedResolved env env <=> source_storedResolved out out)`,
  MESON_TAC[SOURCE_NAMES_SAME_CONSTS;SOURCE_STORED_SAME_CONSTS;SOURCE_STORED_RESOLVED_GROW]);;
let SOURCE_FULL_STORED_SET_CONSTS = prove
 (`!env fe. source_storedResolved(source_flattenEnv(source_fullSetConsts(env_consts env)fe))
   (source_flattenEnv(source_fullSetConsts(env_consts env)fe)) <=> source_storedResolved env env`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_SELF_STORED_SAME_CONSTS THEN REWRITE_TAC[SOURCE_FLATTEN_SET_CONSTS;env_consts]);;
let SOURCE_ACCEPTED_FORMERS_SELF_RESOLVED = prove
 (`!r env p isRec out cvs p1. source_storedResolved env env /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==>
   source_storedResolved out out`,
  MESON_TAC[SOURCE_ACCEPTED_FORMERS_STORED_RESOLVED;SOURCE_STORED_RESOLVED_GROW;SOURCE_CHECK_INDS_PRESENT;SOURCE_NAMES_GROW_PRESENT]);;
let SOURCE_BLOCK_PASS_STORED_RESOLVED = prove
 (`!r fe p isRec q. source_storedResolved(source_flattenEnv fe)(source_flattenEnv fe) /\
   source_checkBlockPass r fe p isRec=INR q ==>
   source_storedResolved(source_flattenEnv(source_passEnv q))(source_flattenEnv(source_passEnv q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]SOURCE_BLOCK_PASS_FORMERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `env1:kenv` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `env_consts(source_flattenEnv(source_passEnv q))=env_consts env1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_FLATTEN_ENV;env_consts];ASM_MESON_TAC[SOURCE_SELF_STORED_SAME_CONSTS;SOURCE_ACCEPTED_FORMERS_SELF_RESOLVED]]);;
let SOURCE_BLOCK_PASS_CTOR_RESOLVED = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   ALL(ALL(\c. source_constsResolve(source_flattenEnv(source_passEnv q))(cv_type(FST c))))(source_passCtors q)`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_PASS;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[SOURCE_PASS_CTORS;SOURCE_PASS_ENV] THEN
  (fun ((asl,w)as goal)->
   let args th=let lhs,rhs=dest_eq(concl th) in let f,xs=strip_comb lhs in
    if fst(dest_const f)="source_checkBlockCtors" then xs,rand rhs else failwith "constructor run" in
   let xs,cs=args(List.find(fun th->can args th)(List.map snd asl)) in
   MP_TAC(SPECL([List.nth xs 4] @ (List.filteri(fun i _->i<4)xs) @ [cs])SOURCE_CHECKED_CTOR_TYPES_RESOLVED)goal) THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_BLOCK_TABLES_STORED_RESOLVED = prove
 (`!entries p fe out. source_storedResolved(source_flattenEnv fe)(source_flattenEnv fe) /\ source_checkBlockTables p entries fe=INR out ==>
   source_storedResolved(source_flattenEnv out)(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `env_consts(source_flattenEnv out)=env_consts(source_flattenEnv fe)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_FLATTEN_ENV;env_consts] THEN ASM_MESON_TAC[SOURCE_BLOCK_TABLES_CONSTANTS];
    ASM_MESON_TAC[SOURCE_SELF_STORED_SAME_CONSTS]]);;
let SOURCE_BLOCK_TAIL_STORED_RESOLVED = prove
 (`!r block q result. source_storedResolved(source_flattenEnv(source_passEnv q))(source_flattenEnv(source_passEnv q)) /\
   ALL(ALL(\c. source_constsResolve(source_flattenEnv(source_passEnv q))(cv_type(FST c))))(source_passCtors q) /\
   source_checkBlockTail r block q=INR result ==> source_storedResolved(source_flattenEnv result)(source_flattenEnv result)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_TAIL_RUN;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  (fun ((asl,w)as goal)->
   let args th=let f,xs=strip_comb(fst(dest_eq(concl th))) in
    if fst(dest_const f)="source_checkBlockTables" then xs else failwith "table run" in
   let ts=args(List.find(fun th->can args th)(List.map snd asl)) in
   MATCH_MP_TAC(SPECL[List.nth ts 1;List.nth ts 0;List.nth ts 2;`result:source_full_env`]SOURCE_BLOCK_TABLES_STORED_RESOLVED)goal) THEN
  ASM_REWRITE_TAC[SOURCE_FULL_STORED_SET_CONSTS] THEN
  (fun ((asl,w)as goal)->
   let args th=let f,xs=strip_comb(fst(dest_eq(concl th))) in
    if fst(dest_const f)="source_genRecCheck" then xs else failwith "generator run" in
   let ra=args(List.find(fun th->can args th)(List.map snd asl)) in
   let ca=snd(strip_comb(rand w)) in
   MATCH_MP_TAC(SPECL(ra@[List.nth ca 3;List.nth ca 0;List.nth ca 2])SOURCE_GEN_REC_STORED_RESOLVED)goal) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_STORED_RESOLVED_GROW THEN
  EXISTS_TAC `source_flattenEnv(source_passEnv q)` THEN REWRITE_TAC[SOURCE_NAMES_GROW_PRESENT;SOURCE_BLOCK_CTORS_PRESENT] THEN
  MATCH_MP_TAC SOURCE_BLOCK_CTORS_STORED_RESOLVED THEN ASM_REWRITE_TAC[]);;
let SOURCE_GENERAL_BLOCK_STORED_RESOLVED = prove
 (`!r fe block p result. source_storedResolved(source_flattenEnv fe)(source_flattenEnv fe) /\ source_checkBlock r fe block p=INR result ==>
   source_storedResolved(source_flattenEnv result)(source_flattenEnv result)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_RUN] THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL[`r:source_calls`;`block:constant_info list`;`q:source_block_pass`;`result:source_full_env`]SOURCE_BLOCK_TAIL_STORED_RESOLVED) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]SOURCE_BLOCK_PASS_STORED_RESOLVED) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]SOURCE_BLOCK_PASS_CTOR_RESOLVED) THEN ASM_REWRITE_TAC[]]);;
let source_resolution_block_store_theorems=[
 "SOURCE_NAMES_SAME_CONSTS",SOURCE_NAMES_SAME_CONSTS;
 "SOURCE_STORED_SAME_CONSTS",SOURCE_STORED_SAME_CONSTS;
 "SOURCE_SELF_STORED_SAME_CONSTS",SOURCE_SELF_STORED_SAME_CONSTS;
 "SOURCE_FULL_STORED_SET_CONSTS",SOURCE_FULL_STORED_SET_CONSTS;
 "SOURCE_ACCEPTED_FORMERS_SELF_RESOLVED",SOURCE_ACCEPTED_FORMERS_SELF_RESOLVED;
 "SOURCE_BLOCK_PASS_STORED_RESOLVED",SOURCE_BLOCK_PASS_STORED_RESOLVED;
 "SOURCE_BLOCK_PASS_CTOR_RESOLVED",SOURCE_BLOCK_PASS_CTOR_RESOLVED;
 "SOURCE_BLOCK_TABLES_STORED_RESOLVED",SOURCE_BLOCK_TABLES_STORED_RESOLVED;
 "SOURCE_BLOCK_TAIL_STORED_RESOLVED",SOURCE_BLOCK_TAIL_STORED_RESOLVED;
 "SOURCE_GENERAL_BLOCK_STORED_RESOLVED",SOURCE_GENERAL_BLOCK_STORED_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION BLOCK STORE VERIFIED] %s\n%!" name)source_resolution_block_store_theorems;;
