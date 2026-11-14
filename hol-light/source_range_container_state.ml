(* Container recursion uses the source's root-stack reset, stored mutual
   group and exact table-preserving active-key transitions. *)
open Con_leche;;
open Source_normal_walk_stack;;
open Source_range_container_frame;;
let SOURCE_NEST_CONT_NEW_RANGE_STATE = prove
 (`!ctx r env stored fuel prog kb n us ds np ni cty st out.
   source_whnfFrames r env /\ source_envScoped stored /\ source_ctxFind ctx=Env_find stored /\
   source_nestStackRange ctx prog /\ ALL(\e. source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   ALL(source_frame(source_hiAt ctx(LENGTH prog)))ds /\ source_nfsRange(source_ctxNumParams ctx) st /\
   source_nestInstType ctx(source_hiAt ctx(LENGTH prog))(SourceNestKey n us ds)=INR(ni,cty) /\
   (!prog' dep e before q. source_nestStackRange ctx prog' /\ source_frame dep e /\ source_nfsRange(source_ctxNumParams ctx) before /\
     source_nestPos r env ctx fuel prog' dep 0 e before=INR q ==> source_nfsRange(source_ctxNumParams ctx)(SND(SND q))) /\
   source_nestContNew ctx r env(source_nestPos r env ctx fuel)prog kb n us ds np cty st=INR out ==>
   source_nfsRange(source_ctxNumParams ctx)(SND out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT_NEW;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_frame(source_hiAt ctx(LENGTH(source_nestWalkStack ctx prog ds))))ds` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_WALK_PARAMETER_FRAMES THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(source_hiAt ctx(LENGTH(source_nestWalkStack ctx prog ds)))cty` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_INST_TYPE_FRAME THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`stored:kenv`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;
      `SourceNestKey n us ds`;`ni:num`] THEN ASM_REWRITE_TAC[SOURCE_KEYARGS];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\p. source_frame(source_hiAt ctx(LENGTH(source_nestWalkStack ctx prog ds)))(SND p))(x:(kname#kexpr)list)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_GROW_GROUP_FRAMES THEN
    MAP_EVERY EXISTS_TAC[`source_nestFrameMates ctx n`;`ctx:source_nest_ctx`;`stored:kenv`;
      `source_hiAt ctx(LENGTH(source_nestWalkStack ctx prog ds))`;`us:klevel list`;`ds:kexpr list`;`[(n:kname,cty:kexpr)]`] THEN
    ASM_REWRITE_TAC[ALL;SND];ALL_TAC] THEN
  SUBGOAL_THEN `source_nfsRange(source_ctxNumParams ctx)(x':source_nest_state)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_FRAME_RANGE_STATE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`stored:kenv`;`fuel:num`;
      `source_nestWalkStack ctx prog ds`;`source_hiAt ctx(LENGTH(source_nestWalkStack ctx prog ds))`;
      `us:klevel list`;`ds:kexpr list`;`np:num`;`x:(kname#kexpr)list`;
      `SourceNestState(source_stateKeys st)(APPEND(MAP(\p. SourceNestKey(FST p)us ds)(x:(kname#kexpr)list))(source_stateActive st))(source_stateCtorNfs st)`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NFS_RANGE_REKEY;SOURCE_NEST_WALK_STACK_RANGE];ALL_TAC] THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`out:source_nest_kind#source_nest_state` then SUBST_ALL_TAC(SYM th) else failwith "container result") THEN
  REWRITE_TAC[SND] THEN MATCH_MP_TAC SOURCE_NFS_RANGE_REKEY THEN ASM_REWRITE_TAC[]);;
let SOURCE_NEST_CONT_KEY_RANGE_STATE = prove
 (`!ctx r env stored fuel prog kb n us ds np ni cty st out.
   source_whnfFrames r env /\ source_envScoped stored /\ source_ctxFind ctx=Env_find stored /\
   source_nestStackRange ctx prog /\ ALL(\e. source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   ALL(source_frame(source_hiAt ctx(LENGTH prog)))ds /\ source_nfsRange(source_ctxNumParams ctx) st /\
   source_nestInstType ctx(source_hiAt ctx(LENGTH prog))(SourceNestKey n us ds)=INR(ni,cty) /\
   (!prog' dep e before q. source_nestStackRange ctx prog' /\ source_frame dep e /\ source_nfsRange(source_ctxNumParams ctx) before /\
     source_nestPos r env ctx fuel prog' dep 0 e before=INR q ==> source_nfsRange(source_ctxNumParams ctx)(SND(SND q))) /\
   source_nestContKey ctx r env(source_nestPos r env ctx fuel)prog kb n us ds np cty st=INR out ==>
   source_nfsRange(source_ctxNumParams ctx)(SND out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT_KEY] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FAIL;distinctness "sum";injectivity "sum"]) THEN
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[SND];
    MATCH_MP_TAC SOURCE_NEST_CONT_NEW_RANGE_STATE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`stored:kenv`;`fuel:num`;
      `prog:source_nest_hole list`;`kb:num`;`n:kname`;`us:klevel list`;`ds:kexpr list`;`np:num`;`ni:num`;`cty:kexpr`;`st:source_nest_state`] THEN
    ASM_REWRITE_TAC[]]);;
let source_range_container_state_theorems=[
 "SOURCE_NEST_CONT_NEW_RANGE_STATE",SOURCE_NEST_CONT_NEW_RANGE_STATE;
 "SOURCE_NEST_CONT_KEY_RANGE_STATE",SOURCE_NEST_CONT_KEY_RANGE_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RANGE CONTAINER STATE VERIFIED] %s\n%!" name)source_range_container_state_theorems;;
