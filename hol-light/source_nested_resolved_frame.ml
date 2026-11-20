(* The actual frame loop preserves cache usability from prior-supported
   constructor callbacks, without requiring a model for the current block. *)
open Con_leche;;
open Source_nested_state_preservation;;
open Source_constructor_key_support;;
open Source_nested_resolved_state;;
open Source_nested_prior_constructors;;
open Source_nested_prior_syntax;;
open Source_resolution_crest;;
let SOURCE_NEST_FRAME_RESOLVED_KEYS = prove
 (`!K ctx r env rec prog hi us ds np grp st out prior.
   source_storedResolved prior env /\ source_ctxFind ctx=Env_find env /\
   ALL(source_constsResolve prior)ds /\ ALL(\p. source_constsResolve prior(SND p))grp /\
   source_keysAll K st /\
   (!prog' dep e before q. source_keysAll K before /\ source_constsResolve prior e /\ rec prog' dep 0 e before=INR q ==>
     source_keysAll K(SND(SND q))) /\
   source_nestFrame ctx r env rec prog hi us ds np grp st=INR out ==> source_keysAll K out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_FRAME;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`x':(constant_val#num)list`;`K:source_nest_key->bool`;`\p:constant_val#num. T`;
    `ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
    `\e:kexpr. rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
    `APPEND(REVERSE(MAP(\p:kname#kexpr. SourceNestHole(SourceNestKey(FST p)us ds)hi)grp))prog`;
    `hi+LENGTH(grp:(kname#kexpr)list)`;`us:klevel list`;`ds:kexpr list`;`MAP FST(grp:(kname#kexpr)list)`;
    `source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp`;`st:source_nest_state`;
    `x'':(source_nest_kind list#kexpr)list#source_nest_state`]SOURCE_NEST_CTORS_KEY_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`cv:constant_val`;`nf:num`;`crest:kexpr`;`ty:kexpr`;`u:klevel`;
      `before:source_nest_state`;`q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `source_constsResolve prior crest` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_CREST_RESOLVES THEN MAP_EVERY EXISTS_TAC
       [`MAP FST(grp:(kname#kexpr)list)`;`us:klevel list`;`ds:kexpr list`;
        `source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp`;`source_instantiateLevels(cv_lparams cv)us(cv_type cv)`] THEN
      ASM_REWRITE_TAC[SOURCE_RESOLVE_LEVELS;ALL_APPEND] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SOURCE_NEST_GROUP_CTOR_RESOLVED THEN MAP_EVERY EXISTS_TAC
         [`env:kenv`;`ctx:source_nest_ctx`;`MAP FST(grp:(kname#kexpr)list)`;`np:num`;`x':(constant_val#num)list`;`nf:num`] THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC SOURCE_NEST_GROUP_HOLES_RESOLVED THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
    MATCH_MP_TAC SOURCE_NEST_FIELDS_RESOLVED_STATE THEN MAP_EVERY EXISTS_TAC
     [`nf:num`;`prior:kenv`;`rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
      `APPEND(REVERSE(MAP(\p:kname#kexpr. SourceNestHole(SourceNestKey(FST p)us ds)hi)grp))prog`;
      `hi+LENGTH(grp:(kname#kexpr)list)`;`0`;`crest:kexpr`;`before:source_nest_state`;
      `FST(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
      `FST(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
      `FST(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`] THEN
    ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;
let source_nested_resolved_frame_theorems=["SOURCE_NEST_FRAME_RESOLVED_KEYS",SOURCE_NEST_FRAME_RESOLVED_KEYS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED RESOLVED FRAME VERIFIED] %s\n%!" name)source_nested_resolved_frame_theorems;;
