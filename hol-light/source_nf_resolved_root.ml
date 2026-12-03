(* Both actual root constructors and later executed class seeds preserve
   historical NF support. All recursive obligations are discharged by the
   fueled walk theorem, rather than supplied by the caller. *)
open Con_leche;;
open Source_nf_resolved_walk;;
open Source_nf_resolved_cont;;
open Source_nf_resolved_constructors;;
open Source_nf_resolved_record;;
open Source_record_property;;
open Source_nest_images_resolution;;
open Source_nested_prior_syntax;;
open Source_positivity_group_name_resolution;;
open Source_nest_root;;
open Source_nest_records;;
open Source_lambda;;
let SOURCE_NEST_ROOT_NFS_RESOLVED = prove
 (`!css r env ctx holes st out.
   source_resolutionCalls env env r /\ source_storedResolved env env /\ source_ctxFind ctx=Env_find env /\
   ALL(source_resolved env)(source_ctxNames ctx) /\ ALL(source_constsResolve env)(source_ctxParams ctx) /\
   ALL(source_constsResolve env)holes /\ ALL(ALL(\c. source_constsResolve env(cv_type(FST c))))css /\
   source_nfAll(source_nfResolved env)st /\ source_nestRoot r env ctx holes css st=INR out ==>
   source_nfAll(source_nfResolved env)(SND out)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NEST_ROOT;injectivity "sum"] THEN MESON_TAC[SND];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "root_tail") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_NEST_ROOT;SOURCE_BIND_SUCCESS;injectivity "sum";ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`out:((source_nest_kind list#kexpr)list)list#source_nest_state` then SUBST_ALL_TAC(SYM th) else failwith "root result") THEN
  SUBGOAL_THEN `source_nfAll(source_nfResolved env)(SND(x:(source_nest_kind list#kexpr)list#source_nest_state))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_CTORS_NFS_RESOLVED THEN
    MAP_EVERY EXISTS_TAC[`h:(constant_val#num)list`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
      `source_whnfWalkFuel`;`[]:source_nest_hole list`;`source_hiAt ctx 0`;`MAP LParam(source_ctxLps ctx)`;
      `source_ctxParams ctx`;`source_ctxNames ctx`;`holes:kexpr list`;`st:source_nest_state`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_REWRITE_TAC[ALL_APPEND];
      MATCH_MP_TAC SOURCE_ROOT_HOLE_IMAGES_RESOLVED THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC[`crest:kexpr`;`dep:num`;`e:kexpr`;`before:source_nest_state`;
       `q:source_nest_kind#(kexpr#source_nest_state)`] THEN STRIP_TAC THEN
      MP_TAC(SPECL[`source_whnfWalkFuel crest`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
       `[]:source_nest_hole list`;`dep:num`;`0`;`e:kexpr`;`before:source_nest_state`;
       `q:source_nest_kind#(kexpr#source_nest_state)`]SOURCE_NEST_POS_NFS_RESOLVED) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_STACK_RESOLVED;ALL];DISCH_THEN ACCEPT_TAC]];ALL_TAC] THEN
  USE_THEN "root_tail"(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`holes:kexpr list`;
    `SND(x:(source_nest_kind list#kexpr)list#source_nest_state)`;
    `x':((source_nest_kind list#kexpr)list)list#source_nest_state`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[SND]]);;
let SOURCE_NEST_SEEDS_NFS_RESOLVED = prove
 (`!seeds r env ctx st out.
   source_resolutionCalls env env r /\ source_storedResolved env env /\ source_ctxFind ctx=Env_find env /\
   ALL(source_resolved env)(source_ctxNames ctx) /\ ALL(source_constsResolve env)(source_ctxParams ctx) /\
   ALL(\seed. ALL(source_constsResolve env)(source_keyArgs(FST seed)))seeds /\
   source_nfAll(source_nfResolved env)st /\ source_nestSeeds r env ctx seeds st=INR out ==>
   source_nfAll(source_nfResolved env)out`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NEST_SEEDS;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "seeds_tail") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_NEST_SEEDS;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_resolved env(source_keyName(FST(h:source_nest_key#num)))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`source_hiAt ctx 0`;`FST(h:source_nest_key#num)`;
     `FST(x:num#kexpr)`;`SND(x:num#kexpr)`]SOURCE_NEST_INST_NAME_RESOLVED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[PAIR];DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `source_constsResolve env(SND(x:num#kexpr))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`env:kenv`;`source_hiAt ctx 0`;`FST(h:source_nest_key#num)`;
     `FST(x:num#kexpr)`;`SND(x:num#kexpr)`]SOURCE_NEST_INST_TYPE_RESOLVED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[PAIR];DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `source_nfAll(source_nfResolved env)(SND(x':source_nest_kind#source_nest_state))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_CONT_KEY_NFS_RESOLVED THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`r:source_calls`;`source_seedFuelGo 1024(source_keyArgs(FST(h:source_nest_key#num)))`;`[]:source_nest_hole list`;`0`;
      `source_keyName(FST(h:source_nest_key#num))`;`source_keyLevels(FST(h:source_nest_key#num))`;
      `source_keyArgs(FST(h:source_nest_key#num))`;`SND(h:source_nest_key#num)`;`SND(x:num#kexpr)`;`st:source_nest_state`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REWRITE_TAC[SOURCE_STACK_RESOLVED;ALL];
      MAP_EVERY X_GEN_TAC[`prog':source_nest_hole list`;`dep:num`;`e:kexpr`;`before:source_nest_state`;
       `q:source_nest_kind#(kexpr#source_nest_state)`] THEN STRIP_TAC THEN
      MP_TAC(SPECL[`source_seedFuelGo 1024(source_keyArgs(FST(h:source_nest_key#num)))`;
       `r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog':source_nest_hole list`;`dep:num`;`0`;
       `e:kexpr`;`before:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`]SOURCE_NEST_POS_NFS_RESOLVED) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]];ALL_TAC] THEN
  USE_THEN "seeds_tail"(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
    `SND(x':source_nest_kind#source_nest_state)`;`out:source_nest_state`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_nf_resolved_root_theorems=[
 "SOURCE_NEST_ROOT_NFS_RESOLVED",SOURCE_NEST_ROOT_NFS_RESOLVED;
 "SOURCE_NEST_SEEDS_NFS_RESOLVED",SOURCE_NEST_SEEDS_NFS_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF RESOLVED ROOT VERIFIED] %s\n%!" name)source_nf_resolved_root_theorems;;
