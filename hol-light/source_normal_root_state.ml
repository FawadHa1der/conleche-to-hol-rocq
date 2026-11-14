(* The actual root constructor traversal preserves the closed retained
   table using the now-proved complete fueled positivity walk. *)
open Con_leche;;
open Source_normal_walk_state;;
let SOURCE_NEST_ROOT_CLOSED_STATE = prove
 (`!css r env stored ctx holes st out.
   source_whnfFrames r env /\ source_envScoped stored /\ source_ctxFind ctx=Env_find stored /\
   ALL(\a. source_bvarBound a=0)(source_ctxParams ctx) /\ source_nfsClosed st /\
   (!ca crest. MEM ca(source_flat css) /\
      source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)holes
       (source_instantiateLevels(cv_lparams(FST ca))(MAP LParam(source_ctxLps ctx))(cv_type(FST ca)))=SOME crest ==>
     source_frame(source_hiAt ctx 0)crest) /\
   source_nestRoot r env ctx holes css st=INR out ==> source_nfsClosed(SND out)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NEST_ROOT;injectivity "sum"] THEN MESON_TAC[SND];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_ROOT;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`out:((source_nest_kind list#kexpr)list)list#source_nest_state` then SUBST_ALL_TAC(SYM th) else failwith "root result") THEN
  SUBGOAL_THEN `source_nfsClosed(SND(x:(source_nest_kind list#kexpr)list#source_nest_state))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_CTORS_CLOSED_STATE THEN
    MAP_EVERY EXISTS_TAC[`h:(constant_val#num)list`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
      `source_whnfWalkFuel`;`[]:source_nest_hole list`;`source_hiAt ctx 0`;`MAP LParam(source_ctxLps ctx)`;
      `source_ctxParams ctx`;`source_ctxNames ctx`;`holes:kexpr list`;`st:source_nest_state`] THEN
    ASM_REWRITE_TAC[SOURCE_NEST_STACK_CLOSED;ALL] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_FLAT;MEM_APPEND];
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC SOURCE_NEST_POS_CLOSED_STATE THEN
      MAP_EVERY EXISTS_TAC[`source_whnfWalkFuel crest`;`r:source_calls`;`env:kenv`;`stored:kenv`;`ctx:source_nest_ctx`;
       `[]:source_nest_hole list`;`dep:num`;`0`;`e:kexpr`;`before:source_nest_state`] THEN
      ASM_REWRITE_TAC[SOURCE_NEST_STACK_CLOSED;ALL] THEN ASM_MESON_TAC[]];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`stored:kenv`;`ctx:source_nest_ctx`;`holes:kexpr list`;
    `SND(x:(source_nest_kind list#kexpr)list#source_nest_state)`;
    `x':((source_nest_kind list#kexpr)list)list#source_nest_state`]) THEN
  ASM_REWRITE_TAC[SND] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[SOURCE_FLAT;MEM_APPEND]);;
let source_normal_root_state_theorems=[
 "SOURCE_NEST_ROOT_CLOSED_STATE",SOURCE_NEST_ROOT_CLOSED_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NORMAL ROOT STATE VERIFIED] %s\n%!" name)source_normal_root_state_theorems;;
