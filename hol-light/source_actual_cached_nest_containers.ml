(* Concrete container expansion in the cached positivity walk. Stored
   constructor types and the literal parameter guards supply the frames;
   the only recursive premise is the smaller walk's induction hypothesis. *)
open Con_leche;;
open Source_actual_cached_knot;;
open Source_actual_cached_nest_machine;;
open Source_actual_cached_nest_fields;;
open Source_actual_cached_nest_constructors;;
open Source_actual_nest_core_monotone;;
open Source_cached_calls;;
open Source_cached_invariant;;
open Source_cached_call_composition;;
open Source_cached_install_guards;;
open Source_cached_inference_operations;;
open Source_cached_memo_lanes;;
open Source_fuel_run_composition;;
open Source_nest_frames;;
open Source_nest_records;;
open Source_nest_context;;
open Source_nest_syntax;;
open Source_container_lookup_scope;;
open Source_container_type_frames;;
open Source_container_hole_frames;;
open Source_normal_walk_stack;;
open Source_hole_binding_scope;;
open Source_declaration_checks;;
open Source_frame;;
open Source_nat_reduction;;
open Source_block_telescope;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ACTUAL_CACHED_NEST_FRAME_SIMULATION = prove
 (`!fuel mode env fe ctx rec family prog hi us ds np grp nest st out next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_ctxFind ctx=Env_find env /\ source_cachedNestRecSim mode env rec family /\
   (!pg dep kb e ns.source_fuelMonotone(\f.family f pg dep kb e ns)) /\
   ALL(source_frame hi)ds /\ ALL(\p.source_frame hi(SND p))grp /\
   source_cachedOK mode env st /\
   source_actualCachedNestFrame fuel mode fe ctx rec prog hi us ds np grp nest st=INR(out,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\f.source_nestFrame ctx(source_pureKnot mode f)env(family f)
    prog hi us ds np grp nest)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ty middle cs rows.
   source_cachedCallInfer(source_actualCachedKnot fuel mode fe)hi
    (mkAppN(EConst(FST(source_getDefault grp 0(NAnon,ESort LZero)))us)ds)st=INR(ty,middle) /\
   source_nestGroupCtors ctx np(MAP FST grp)=INR cs /\
   source_actualCachedNestCtors cs fuel mode fe ctx(\unused.rec)
    (APPEND(REVERSE(MAP(\p.SourceNestHole(SourceNestKey(FST p)us ds)hi)grp))prog)
    (hi+LENGTH grp)us ds(MAP FST grp)(source_mapIdx(\i p.EFVar(hi+i)(SND p))grp)
    nest middle=INR((rows,out),next)`
   (X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `middle:source_cached_state`
    (X_CHOOSE_THEN `cs:(constant_val#num)list`(X_CHOOSE_THEN `rows:(source_nest_kind list#kexpr)list` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_NEST_FRAME;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_LIFT_RUN;
     SOURCE_CACHED_PURE_RUN;LET_DEF;LET_END_DEF;PAIR;FST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\
   source_fuelRuns(\f.source_call_infer(source_pureKnot mode f)env hi
    (mkAppN(EConst(FST(source_getDefault grp 0(NAnon,ESort LZero)))us)ds))ty`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_INFER_RUN_LOCAL;
     SOURCE_FRAME_MKAPPN;SOURCE_FRAME_CONSTANT];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\c.source_fvarRange(cv_type(FST c))=0 /\ source_bvarBound(cv_type(FST c))=0)cs`
   ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NEST_GROUP_TYPES_SCOPED];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_frame(hi+LENGTH grp))
    (APPEND ds(source_mapIdx(\i p:kname#kexpr.EFVar(hi+i)(SND p))grp))` ASSUME_TAC THENL
   [REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ALL(source_frame hi)ds` THEN MATCH_MP_TAC MONO_ALL THEN
      GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_FRAME_MONO THEN
      EXISTS_TAC `hi:num` THEN ASM_REWRITE_TAC[LE_ADD];
      ASM_MESON_TAC[SOURCE_NEST_FRAME_HOLES_FRAMED]];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\f.source_nestCtors ctx(source_pureKnot mode f)env(\unused.family f)
    (APPEND(REVERSE(MAP(\p.SourceNestHole(SourceNestKey(FST p)us ds)hi)grp))prog)
    (hi+LENGTH grp)us ds(MAP FST grp)(source_mapIdx(\i p.EFVar(hi+i)(SND p))grp)
    cs nest)(rows,out)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_NEST_CTORS_SIMULATION;LENGTH_MAP;SOURCE_MAP_IDX_LENGTH];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.source_call_infer(source_pureKnot mode f)env hi
    (mkAppN(EConst(FST(source_getDefault grp 0(NAnon,ESort LZero)))us)ds)=INR ty /\
   source_nestCtors ctx(source_pureKnot mode f)env(\unused.family f)
    (APPEND(REVERSE(MAP(\p.SourceNestHole(SourceNestKey(FST p)us ds)hi)grp))prog)
    (hi+LENGTH grp)us ds(MAP FST grp)(source_mapIdx(\i p.EFVar(hi+i)(SND p))grp)
    cs nest=INR(rows,out)` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_SIMP_TAC[SOURCE_NEST_CTORS_CORE_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_NEST_FRAME;SOURCE_BIND_SUCCESS;LET_DEF;LET_END_DEF;SND] THEN
    ASM_MESON_TAC[]]);;
let SOURCE_ACTUAL_CACHED_NEST_NEW_SIMULATION = prove
 (`!fuel mode env fe ctx rec family prog kb n us ds np ni cty nest st kind out next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_ctxFind ctx=Env_find env /\ source_cachedNestRecSim mode env rec family /\
   (!pg dep k e ns.source_fuelMonotone(\f.family f pg dep k e ns)) /\
   ALL(source_frame(source_hiAt ctx(LENGTH prog)))ds /\
   source_nestInstType ctx(source_hiAt ctx(LENGTH prog))(SourceNestKey n us ds)=INR(ni,cty) /\
   source_cachedOK mode env st /\
   source_actualCachedNestContNew fuel mode fe ctx rec prog kb n us ds np cty nest st=INR((kind,out),next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\f.source_nestContNew ctx(source_pureKnot mode f)env(family f)
    prog kb n us ds np cty nest)(kind,out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `wp=source_nestWalkStack ctx prog ds` THEN
  SUBGOAL_THEN `ALL(source_frame(source_hiAt ctx(LENGTH wp)))ds` ASSUME_TAC THENL
   [EXPAND_TAC "wp" THEN ASM_MESON_TAC[SOURCE_NEST_WALK_PARAMETER_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(source_hiAt ctx(LENGTH wp))cty` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_INST_TYPE_FRAME;SOURCE_KEYARGS];ALL_TAC] THEN
  SUBGOAL_THEN `?grp after.
   source_nestGrowGroup ctx(source_hiAt ctx(LENGTH wp))us ds(source_nestFrameMates ctx n)[(n,cty)]=INR grp /\
   source_actualCachedNestFrame fuel mode fe ctx rec wp(source_hiAt ctx(LENGTH wp))us ds np grp
    (SourceNestState(source_stateKeys nest)
     (APPEND(MAP(\p.SourceNestKey(FST p)us ds)grp)(source_stateActive nest))
     (source_stateCtorNfs nest))st=INR(after,next) /\
   kind=SourceNested(~(kb=0)) /\
   out=SourceNestState(if source_rootParams ctx ds then source_nestAcceptGroup us ds grp(source_stateKeys after)
     else source_stateKeys after)(source_stateActive nest)(source_stateCtorNfs after)`
   (X_CHOOSE_THEN `grp:(kname#kexpr)list`(X_CHOOSE_THEN `after:source_nest_state` STRIP_ASSUME_TAC)) THENL
   [EXPAND_TAC "wp" THEN ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_NEST_CONT_NEW;SOURCE_CACHED_BIND_RUN;
     SOURCE_CACHED_LIFT_RUN;SOURCE_CACHED_PURE_RUN;LET_DEF;LET_END_DEF];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\p.source_frame(source_hiAt ctx(LENGTH wp))(SND p))grp` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_GROW_GROUP_FRAMES;ALL;SND];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\f.source_nestFrame ctx(source_pureKnot mode f)env(family f)
    wp(source_hiAt ctx(LENGTH wp))us ds np grp
    (SourceNestState(source_stateKeys nest)
     (APPEND(MAP(\p.SourceNestKey(FST p)us ds)grp)(source_stateActive nest))
     (source_stateCtorNfs nest)))after` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_NEST_FRAME_SIMULATION];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "wp" THEN
  ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_NEST_CONT_NEW;SOURCE_BIND_SUCCESS;LET_DEF;LET_END_DEF]);;
let SOURCE_ACTUAL_CACHED_NEST_KEY_SIMULATION = prove
 (`!fuel mode env fe ctx rec family prog kb n us ds np ni cty nest st kind out next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_ctxFind ctx=Env_find env /\ source_cachedNestRecSim mode env rec family /\
   (!pg dep k e ns.source_fuelMonotone(\f.family f pg dep k e ns)) /\
   ALL(source_frame(source_hiAt ctx(LENGTH prog)))ds /\
   source_nestInstType ctx(source_hiAt ctx(LENGTH prog))(SourceNestKey n us ds)=INR(ni,cty) /\
   source_cachedOK mode env st /\
   source_actualCachedNestContKey fuel mode fe ctx rec prog kb n us ds np cty nest st=INR((kind,out),next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\f.source_nestContKey ctx(source_pureKnot mode f)env(family f)
    prog kb n us ds np cty nest)(kind,out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_NEST_CONT_KEY;SOURCE_NEST_CONT_KEY] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_THROW_NO_RUN] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE;PAIR_EQ] THENL
   [MESON_TAC[];MESON_TAC[SOURCE_ACTUAL_CACHED_NEST_NEW_SIMULATION]]);;
let SOURCE_ACTUAL_CACHED_NEST_CONT_SIMULATION = prove
 (`!fuel mode env fe ctx rec family prog kb n us args dep nest st kind out next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_ctxFind ctx=Env_find env /\ source_cachedNestRecSim mode env rec family /\
   (!pg d k e ns.source_fuelMonotone(\f.family f pg d k e ns)) /\
   ALL(source_frame dep)args /\ source_cachedOK mode env st /\
   source_actualCachedNestCont fuel mode fe ctx rec prog kb n us args nest st=INR((kind,out),next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\f.source_nestCont ctx(source_pureKnot mode f)env(family f)
    prog kb n us args nest)(kind,out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?np cs ni cty.
   source_nestContainer ctx n=SOME(np,cs) /\ ~(LENGTH args<np) /\
   ALL(\x.~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))x)
    (source_drop np args) /\ ~(n=quotName) /\
   ALL(\x.source_bvarBound x=0 /\ source_fvarRange x<=source_hiAt ctx(LENGTH prog))(source_take np args) /\
   source_nestInstType ctx(source_hiAt ctx(LENGTH prog))(SourceNestKey n us(source_take np args))=INR(ni,cty) /\
   LENGTH args=np+ni /\
   source_actualCachedNestContKey fuel mode fe ctx rec prog kb n us(source_take np args)np cty nest st=
    INR((kind,out),next)`
   (X_CHOOSE_THEN `np:num`(X_CHOOSE_THEN `cs:(constant_val#num)list`
    (X_CHOOSE_THEN `ni:num`(X_CHOOSE_THEN `cty:kexpr` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_NEST_CONT;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_LIFT_RUN;
     SOURCE_CACHED_REQUIRE_RUN;SOURCE_UNWRAP_RUN;PAIR;FST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_frame(source_hiAt ctx(LENGTH prog)))(source_take np args)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_ARGUMENT_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\f.source_nestContKey ctx(source_pureKnot mode f)env(family f)
    prog kb n us(source_take np args)np cty nest)(kind,out)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_NEST_KEY_SIMULATION];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_NEST_CONT;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;
   SOURCE_GUARD_RUN;FST;SND]);;
let source_actual_cached_nest_containers_theorems=[
 "SOURCE_ACTUAL_CACHED_NEST_FRAME_SIMULATION",SOURCE_ACTUAL_CACHED_NEST_FRAME_SIMULATION;
 "SOURCE_ACTUAL_CACHED_NEST_NEW_SIMULATION",SOURCE_ACTUAL_CACHED_NEST_NEW_SIMULATION;
 "SOURCE_ACTUAL_CACHED_NEST_KEY_SIMULATION",SOURCE_ACTUAL_CACHED_NEST_KEY_SIMULATION;
 "SOURCE_ACTUAL_CACHED_NEST_CONT_SIMULATION",SOURCE_ACTUAL_CACHED_NEST_CONT_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED NEST CONTAINERS VERIFIED] %s\n%!" name)source_actual_cached_nest_containers_theorems;;
