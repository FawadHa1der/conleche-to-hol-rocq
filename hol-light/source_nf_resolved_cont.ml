(* Actual fresh/cache container branches preserve the full normalized
   table support, following the recorded lookup and ancestor-stack reset. *)
open Con_leche;;
open Source_inference;;
open Source_nf_resolved_frame;;
open Source_nf_resolved_record;;
open Source_nf_resolved_group;;
open Source_record_property;;
open Source_nested_prior_syntax;;
open Source_positivity_group_name_resolution;;
open Source_resolution_syntax;;
open Source_nest_frames;;
open Source_nest_records;;
open Source_lambda;;
open Source_block_telescope;;
open Source_declaration_checks;;
let SOURCE_NEST_CONT_NEW_NFS_RESOLVED = prove
 (`!ctx r env fuel prog kb n us ds np cty st out.
   source_resolutionCalls env env r /\ source_storedResolved env env /\ source_ctxFind ctx=Env_find env /\
   ALL(source_resolved env)(source_ctxNames ctx) /\ ALL(source_constsResolve env)(source_ctxParams ctx) /\
   source_stackResolved env prog /\ ALL(source_constsResolve env)ds /\
   source_resolved env n /\ source_constsResolve env cty /\
   source_nfAll(source_nfResolved env)st /\
   (!prog' dep e before q. source_stackResolved env prog' /\
     source_nfAll(source_nfResolved env)before /\ source_constsResolve env e /\
     source_nestPos r env ctx fuel prog' dep 0 e before=INR q ==>
     source_nfAll(source_nfResolved env)(SND(SND q))) /\
   source_nestContNew ctx r env(source_nestPos r env ctx fuel)prog kb n us ds np cty st=INR out ==>
   source_nfAll(source_nfResolved env)(SND out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT_NEW;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_resolved env)(MAP FST(x:(kname#kexpr)list))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_GROW_GROUP_NAMES_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`source_nestFrameMates ctx n`;`ctx:source_nest_ctx`;`source_hiAt ctx(LENGTH(source_nestWalkStack ctx prog ds))`;
      `us:klevel list`;`ds:kexpr list`;`[(n:kname,cty:kexpr)]`] THEN
    ASM_REWRITE_TAC[MAP;ALL;FST];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\p:kname#kexpr. source_constsResolve env(SND p))(x:(kname#kexpr)list)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_GROW_GROUP_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`source_nestFrameMates ctx n`;`ctx:source_nest_ctx`;`env:kenv`;`source_hiAt ctx(LENGTH(source_nestWalkStack ctx prog ds))`;
      `us:klevel list`;`ds:kexpr list`;`[(n:kname,cty:kexpr)]`] THEN
    ASM_REWRITE_TAC[ALL;SND];ALL_TAC] THEN
  SUBGOAL_THEN `source_nfAll(source_nfResolved env)(x':source_nest_state)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_FRAME_NFS_RESOLVED THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`r:source_calls`;`fuel:num`;`source_nestWalkStack ctx prog ds`;
      `source_hiAt ctx(LENGTH(source_nestWalkStack ctx prog ds))`;`us:klevel list`;`ds:kexpr list`;
      `np:num`;`x:(kname#kexpr)list`;
      `SourceNestState(source_stateKeys st)(APPEND(MAP(\p. SourceNestKey(FST p)us ds)(x:(kname#kexpr)list))(source_stateActive st))(source_stateCtorNfs st)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_STACK_RESOLVED_WALK THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC SOURCE_NF_ALL_REKEY THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`out:source_nest_kind#source_nest_state` then SUBST_ALL_TAC(SYM th) else failwith "container result") THEN
  REWRITE_TAC[SND] THEN MATCH_MP_TAC SOURCE_NF_ALL_REKEY THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_NEST_CONT_KEY_NFS_RESOLVED = prove
 (`!ctx r env fuel prog kb n us ds np cty st out.
   source_resolutionCalls env env r /\ source_storedResolved env env /\ source_ctxFind ctx=Env_find env /\
   ALL(source_resolved env)(source_ctxNames ctx) /\ ALL(source_constsResolve env)(source_ctxParams ctx) /\
   source_stackResolved env prog /\ ALL(source_constsResolve env)ds /\
   source_resolved env n /\ source_constsResolve env cty /\
   source_nfAll(source_nfResolved env)st /\
   (!prog' dep e before q. source_stackResolved env prog' /\
     source_nfAll(source_nfResolved env)before /\ source_constsResolve env e /\
     source_nestPos r env ctx fuel prog' dep 0 e before=INR q ==>
     source_nfAll(source_nfResolved env)(SND(SND q))) /\
   source_nestContKey ctx r env(source_nestPos r env ctx fuel)prog kb n us ds np cty st=INR out ==>
   source_nfAll(source_nfResolved env)(SND out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT_KEY] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FAIL;distinctness "sum";injectivity "sum"]) THEN
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[SND];
    MATCH_MP_TAC SOURCE_NEST_CONT_NEW_NFS_RESOLVED THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`r:source_calls`;`fuel:num`;`prog:source_nest_hole list`;`kb:num`;`n:kname`;`us:klevel list`;
      `ds:kexpr list`;`np:num`;`cty:kexpr`;`st:source_nest_state`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let SOURCE_NEST_CONT_NFS_RESOLVED = prove
 (`!ctx r env fuel prog kb n us args st out.
   source_resolutionCalls env env r /\ source_storedResolved env env /\ source_ctxFind ctx=Env_find env /\
   ALL(source_resolved env)(source_ctxNames ctx) /\ ALL(source_constsResolve env)(source_ctxParams ctx) /\
   source_stackResolved env prog /\ ALL(source_constsResolve env)args /\
   source_nfAll(source_nfResolved env)st /\
   (!prog' dep e before q. source_stackResolved env prog' /\
     source_nfAll(source_nfResolved env)before /\ source_constsResolve env e /\
     source_nestPos r env ctx fuel prog' dep 0 e before=INR q ==>
     source_nfAll(source_nfResolved env)(SND(SND q))) /\
   source_nestCont ctx r env(source_nestPos r env ctx fuel)prog kb n us args st=INR out ==>
   source_nfAll(source_nfResolved env)(SND out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_constsResolve env)(source_take(FST(x:num#(constant_val#num)list))(args:kexpr list))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RESOLVE_TAKE THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_resolved env(n:kname)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;
     `SourceNestKey n us(source_take(FST(x:num#(constant_val#num)list))(args:kexpr list))`;
     `FST(x'''':num#kexpr)`;`SND(x'''':num#kexpr)`]SOURCE_NEST_INST_NAME_RESOLVED) THEN
    REWRITE_TAC[SOURCE_KEYNAME] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[PAIR];DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `source_constsResolve env(SND(x'''':num#kexpr))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`env:kenv`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;
     `SourceNestKey n us(source_take(FST(x:num#(constant_val#num)list))(args:kexpr list))`;
     `FST(x'''':num#kexpr)`;`SND(x'''':num#kexpr)`]SOURCE_NEST_INST_TYPE_RESOLVED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_KEYARGS;PAIR];DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_NEST_CONT_KEY_NFS_RESOLVED THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`r:source_calls`;`fuel:num`;`prog:source_nest_hole list`;`kb:num`;`n:kname`;`us:klevel list`;
    `source_take(FST(x:num#(constant_val#num)list))(args:kexpr list)`;
    `FST(x:num#(constant_val#num)list)`;`SND(x'''':num#kexpr)`;`st:source_nest_state`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_nf_resolved_cont_theorems=[
 "SOURCE_NEST_CONT_NEW_NFS_RESOLVED",SOURCE_NEST_CONT_NEW_NFS_RESOLVED;
 "SOURCE_NEST_CONT_KEY_NFS_RESOLVED",SOURCE_NEST_CONT_KEY_NFS_RESOLVED;
 "SOURCE_NEST_CONT_NFS_RESOLVED",SOURCE_NEST_CONT_NFS_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF RESOLVED CONT VERIFIED] %s\n%!" name)source_nf_resolved_cont_theorems;;
