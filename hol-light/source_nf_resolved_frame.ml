(* The executed mutual frame propagates historical NF support from the
   actual stored constructor signatures and the supported ancestor stack. *)
open Con_leche;;
open Source_nf_resolved_constructors;;
open Source_nf_resolved_record;;
open Source_nested_prior_constructors;;
open Source_nested_prior_syntax;;
open Source_nest_images_resolution;;
open Source_nest_frames;;
open Source_lambda;;
let SOURCE_NEST_FRAME_NFS_RESOLVED = prove
 (`!ctx r env fuel prog hi us ds np grp st out.
   source_resolutionCalls env env r /\ source_storedResolved env env /\ source_ctxFind ctx=Env_find env /\
   ALL(source_resolved env)(source_ctxNames ctx) /\ ALL(source_constsResolve env)(source_ctxParams ctx) /\
   source_stackResolved env prog /\ ALL(source_resolved env)(MAP FST grp) /\
   ALL(source_constsResolve env)ds /\ ALL(\p. source_constsResolve env(SND p))grp /\
   source_nfAll(source_nfResolved env)st /\
   (!prog' dep e before q. source_stackResolved env prog' /\
     source_nfAll(source_nfResolved env)before /\ source_constsResolve env e /\
     source_nestPos r env ctx fuel prog' dep 0 e before=INR q ==>
     source_nfAll(source_nfResolved env)(SND(SND q))) /\
   source_nestFrame ctx r env(source_nestPos r env ctx fuel)prog hi us ds np grp st=INR out ==>
   source_nfAll(source_nfResolved env)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_FRAME;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`out:source_nest_state` then SUBST_ALL_TAC(SYM th) else failwith "frame result") THEN
  ABBREV_TAC `ext=APPEND(REVERSE(MAP(\p:kname#kexpr. SourceNestHole(SourceNestKey(FST p)us ds)hi)grp))prog` THEN
  SUBGOAL_THEN `source_stackResolved env ext` ASSUME_TAC THENL
   [EXPAND_TAC "ext" THEN MATCH_MP_TAC SOURCE_STACK_RESOLVED_GROUP THEN REPEAT CONJ_TAC THEN FIRST_ASSUM(fun th->ACCEPT_TAC(BETA_RULE th));ALL_TAC] THEN
  MP_TAC(SPECL[`x':(constant_val#num)list`;`env:kenv`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
   `\crest:kexpr. fuel:num`;`ext:source_nest_hole list`;`hi+LENGTH(grp:(kname#kexpr)list)`;
   `us:klevel list`;`ds:kexpr list`;`MAP FST(grp:(kname#kexpr)list)`;
   `source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp`;`st:source_nest_state`;
   `x'':(source_nest_kind list#kexpr)list#source_nest_state`]SOURCE_NEST_CTORS_NFS_RESOLVED) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `c:constant_val#num` THEN DISCH_TAC THEN
      MP_TAC(SPECL[`env:kenv`;`env:kenv`;`ctx:source_nest_ctx`;`MAP FST(grp:(kname#kexpr)list)`;
       `np:num`;`x':(constant_val#num)list`;`FST(c:constant_val#num)`;`SND(c:constant_val#num)`]
       SOURCE_NEST_GROUP_CTOR_RESOLVED) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[PAIR];DISCH_THEN ACCEPT_TAC];
      REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL [FIRST_ASSUM(fun th->ACCEPT_TAC(BETA_RULE th));ALL_TAC] THEN
      MATCH_MP_TAC SOURCE_NEST_GROUP_HOLES_RESOLVED THEN FIRST_ASSUM(fun th->ACCEPT_TAC(BETA_RULE th));
      MATCH_MP_TAC SOURCE_NEST_HOLE_IMAGES_RESOLVED THEN
      ASM_REWRITE_TAC[GSYM SOURCE_STACK_RESOLVED];
      MAP_EVERY X_GEN_TAC[`crest:kexpr`;`dep:num`;`e:kexpr`;`before:source_nest_state`;
       `q:source_nest_kind#(kexpr#source_nest_state)`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL[`ext:source_nest_hole list`;`dep:num`;`e:kexpr`;`before:source_nest_state`;
       `q:source_nest_kind#(kexpr#source_nest_state)`]) THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM(fun th->ACCEPT_TAC(BETA_RULE th));DISCH_THEN ACCEPT_TAC];
      BETA_TAC THEN FIRST_ASSUM(fun th->ACCEPT_TAC(BETA_RULE th))];
    DISCH_THEN ACCEPT_TAC]);;
let source_nf_resolved_frame_theorems=["SOURCE_NEST_FRAME_NFS_RESOLVED",SOURCE_NEST_FRAME_NFS_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF RESOLVED FRAME VERIFIED] %s\n%!" name)source_nf_resolved_frame_theorems;;
