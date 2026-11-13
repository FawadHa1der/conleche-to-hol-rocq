(* Old constant records survive the exact full block pass and generated tail.
   Input-relative freshness suffices; no new distinctness guard is assumed. *)
open Con_leche;;
open Source_resolution_lookup_growth;;
let SOURCE_BLOCK_PASS_LOOKUP_GROWTH = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   source_lookupGrowth(source_flattenEnv fe)(source_flattenEnv(source_passEnv q))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]SOURCE_BLOCK_PASS_FORMERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `env1:kenv` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_TRANS THEN EXISTS_TAC `env1:kenv` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_LOOKUP_GROWTH];
    MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_SAME_CONSTS THEN ASM_REWRITE_TAC[SOURCE_FLATTEN_ENV;env_consts]]);;
let SOURCE_BLOCK_PASS_CTOR_FRESH = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   ALL(ALL(\c. Env_find(source_flattenEnv(source_passEnv q))(cv_name(FST c))=NONE))(source_passCtors q)`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_PASS;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[SOURCE_PASS_CTORS;SOURCE_PASS_ENV] THEN
  (fun ((asl,w)as goal)->
   let args th=let lhs,rhs=dest_eq(concl th) in let f,xs=strip_comb lhs in
    if fst(dest_const f)="source_checkBlockCtors" then xs,rand rhs else failwith "constructor run" in
   let xs,cs=args(List.find(fun th->can args th)(List.map snd asl)) in
   MP_TAC(SPECL([List.nth xs 4] @ (List.filteri(fun i _->i<4)xs) @ [cs])SOURCE_CHECKED_CTORS_FRESH)goal) THEN ASM_REWRITE_TAC[]);;
let SOURCE_BLOCK_TABLES_LOOKUP_GROWTH = prove
 (`!entries p fe out. source_checkBlockTables p entries fe=INR out ==>
   source_lookupGrowth(source_flattenEnv fe)(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_SAME_CONSTS THEN
  REWRITE_TAC[SOURCE_FLATTEN_ENV;env_consts] THEN ASM_MESON_TAC[SOURCE_BLOCK_TABLES_CONSTANTS]);;
let SOURCE_FULL_SET_LOOKUP_GROWTH = prove
 (`!env fe. source_lookupGrowth env(source_flattenEnv(source_fullSetConsts(env_consts env)fe))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_SAME_CONSTS THEN REWRITE_TAC[SOURCE_FLATTEN_SET_CONSTS;env_consts]);;
let SOURCE_BLOCK_TAIL_LOOKUP_GROWTH = prove
 (`!r block q result. ALL(ALL(\c. Env_find(source_flattenEnv(source_passEnv q))(cv_name(FST c))=NONE))(source_passCtors q) /\
   source_checkBlockTail r block q=INR result ==>
   source_lookupGrowth(source_flattenEnv(source_passEnv q))(source_flattenEnv result)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_TAIL_RUN;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  (fun ((asl,w)as goal)->
   let args th=let lhs,rhs=dest_eq(concl th) in let f,xs=strip_comb lhs in
    if fst(dest_const f)="source_checkBlockTables" then xs else failwith "table run" in
   let xs=args(List.find(fun th->can args th)(List.map snd asl)) in
   let fe=List.nth xs 2 in
   (MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_TRANS THEN EXISTS_TAC(mk_comb(`source_flattenEnv`,fe)))goal) THEN CONJ_TAC THENL
   [ALL_TAC;FIRST_ASSUM(fun th ->
    let lhs,rhs=dest_eq(concl th) in let f,xs=strip_comb lhs in
    if fst(dest_const f)<>"source_checkBlockTables" then failwith "table run" else
    MATCH_ACCEPT_TAC(MATCH_MP(SPECL[List.nth xs 1;List.nth xs 0;List.nth xs 2;rand rhs]SOURCE_BLOCK_TABLES_LOOKUP_GROWTH)th))] THEN
  (fun ((_,w)as goal)->let _,xs=strip_comb w in
   let env=rand(hd(snd(strip_comb(rand(List.nth xs 1))))) in
   (MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_TRANS THEN EXISTS_TAC env)goal) THEN REWRITE_TAC[SOURCE_FULL_SET_LOOKUP_GROWTH] THEN
  (fun ((asl,w)as goal)->
   let args th=let f,xs=strip_comb(fst(dest_eq(concl th))) in
    if fst(dest_const f)="source_genRecCheck" then xs else failwith "generator run" in
   let xs=args(List.find(fun th->can args th)(List.map snd asl)) in
   (MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_TRANS THEN EXISTS_TAC(List.nth xs 1))goal) THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_CTORS_LOOKUP_GROWTH THEN ASM_REWRITE_TAC[SOURCE_LOOKUP_GROWTH];
    (fun ((asl,w)as goal)->
     let args th=let f,xs=strip_comb(fst(dest_eq(concl th))) in
      if fst(dest_const f)="source_genRecCheck" then xs else failwith "generator run" in
     let ra=args(List.find(fun th->can args th)(List.map snd asl)) in
     let ca=snd(strip_comb(rand w)) in
     MATCH_MP_TAC(SPECL(ra@[List.nth ca 3;List.nth ca 0;List.nth ca 2])SOURCE_GEN_REC_LOOKUP_GROWTH)goal) THEN ASM_REWRITE_TAC[]]);;
let SOURCE_GENERAL_BLOCK_LOOKUP_GROWTH = prove
 (`!r fe block p result. source_checkBlock r fe block p=INR result ==>
   source_lookupGrowth(source_flattenEnv fe)(source_flattenEnv result)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_RUN] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_TRANS THEN EXISTS_TAC `source_flattenEnv(source_passEnv q)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]SOURCE_BLOCK_PASS_LOOKUP_GROWTH) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(SPECL[`r:source_calls`;`block:constant_info list`;`q:source_block_pass`;`result:source_full_env`]SOURCE_BLOCK_TAIL_LOOKUP_GROWTH) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]SOURCE_BLOCK_PASS_CTOR_FRESH) THEN ASM_REWRITE_TAC[]]);;
let source_resolution_block_growth_theorems=[
 "SOURCE_BLOCK_PASS_LOOKUP_GROWTH",SOURCE_BLOCK_PASS_LOOKUP_GROWTH;
 "SOURCE_BLOCK_PASS_CTOR_FRESH",SOURCE_BLOCK_PASS_CTOR_FRESH;
 "SOURCE_BLOCK_TABLES_LOOKUP_GROWTH",SOURCE_BLOCK_TABLES_LOOKUP_GROWTH;
 "SOURCE_FULL_SET_LOOKUP_GROWTH",SOURCE_FULL_SET_LOOKUP_GROWTH;
 "SOURCE_BLOCK_TAIL_LOOKUP_GROWTH",SOURCE_BLOCK_TAIL_LOOKUP_GROWTH;
 "SOURCE_GENERAL_BLOCK_LOOKUP_GROWTH",SOURCE_GENERAL_BLOCK_LOOKUP_GROWTH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION BLOCK GROWTH VERIFIED] %s\n%!" name)source_resolution_block_growth_theorems;;
