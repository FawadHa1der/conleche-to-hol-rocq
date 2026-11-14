(* Actual mutual-container expansion preserves the retained normal-form
   table from the smaller-fuel positivity invariant. *)
open Con_leche;;
open Source_normal_constructor_state;;
open Source_container_lookup_scope;;
open Source_container_hole_frames;;
let SOURCE_NEST_FRAME_CLOSED_STATE = prove
 (`!ctx r env stored fuel prog hi us ds np grp st out.
   source_whnfFrames r env /\ source_envScoped stored /\ source_ctxFind ctx=Env_find stored /\
   source_nestStackClosed prog /\ ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   ALL(source_frame hi)ds /\ ALL(\p. source_frame hi(SND p))grp /\ source_nfsClosed st /\
   (!prog' dep e before q. source_nestStackClosed prog' /\ source_frame dep e /\ source_nfsClosed before /\
     source_nestPos r env ctx fuel prog' dep 0 e before=INR q ==> source_nfsClosed(SND(SND q))) /\
   source_nestFrame ctx r env(source_nestPos r env ctx fuel)prog hi us ds np grp st=INR out ==>
   source_nfsClosed out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_FRAME;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`out:source_nest_state` then SUBST_ALL_TAC(SYM th) else failwith "frame result") THEN
  SUBGOAL_THEN `source_nestStackClosed(APPEND(REVERSE(MAP(\p. SourceNestHole(SourceNestKey(FST p)us ds)hi)(grp:(kname#kexpr)list)))prog)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_FRAME_STACK_CLOSED THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ALL(source_frame hi)ds` THEN MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[SOURCE_FRAME] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\ca. source_fvarRange(cv_type(FST ca))=0 /\ source_bvarBound(cv_type(FST ca))=0)(x':(constant_val#num)list)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_GROUP_TYPES_SCOPED THEN
    MAP_EVERY EXISTS_TAC[`MAP FST(grp:(kname#kexpr)list)`;`ctx:source_nest_ctx`;`stored:kenv`;`np:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_NEST_CTORS_CLOSED_STATE THEN
  MAP_EVERY EXISTS_TAC[`x':(constant_val#num)list`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`\crest:kexpr. fuel:num`;
    `APPEND(REVERSE(MAP(\p. SourceNestHole(SourceNestKey(FST p)us ds)hi)(grp:(kname#kexpr)list)))prog`;`hi+LENGTH(grp:(kname#kexpr)list)`;
    `us:klevel list`;`ds:kexpr list`;`MAP FST(grp:(kname#kexpr)list)`;
    `source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp`;`st:source_nest_state`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL[`grp:(kname#kexpr)list`;`hi:num`;`ds:kexpr list`;`us:klevel list`;
      `source_instantiateLevels(cv_lparams(FST(ca:constant_val#num)))us(cv_type(FST ca))`;`crest:kexpr`]SOURCE_NEST_FRAME_CREST_FRAMED) THEN
    ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[ALL_MEM];
    ASM_MESON_TAC[]]);;
let source_normal_container_frame_theorems=[
 "SOURCE_NEST_FRAME_CLOSED_STATE",SOURCE_NEST_FRAME_CLOSED_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NORMAL CONTAINER FRAME VERIFIED] %s\n%!" name)source_normal_container_frame_theorems;;
