(* Complete cached positivity-walk induction. The final statement has
   neither a recursive simulation callback nor a core-fuel bound. *)
open Con_leche;;
open Source_actual_cached_knot;;
open Source_actual_cached_nest_machine;;
open Source_actual_cached_nest_fields;;
open Source_actual_cached_nest_containers;;
open Source_actual_nest_core_monotone;;
open Source_cached_calls;;
open Source_cached_invariant;;
open Source_cached_bulk_leaf_simulation;;
open Source_cached_install_guards;;
open Source_cached_inference_operations;;
open Source_cached_memo_lanes;;
open Source_fuel_run_composition;;
open Source_nest_walk;;
open Source_nest_records;;
open Source_nest_frames;;
open Source_nest_context;;
open Source_nest_syntax;;
open Source_frame;;
open Source_io_app;;
open Source_ordinary_ctor;;
open Source_block_telescope;;
open Source_declaration_checks;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ACTUAL_CACHED_NEST_POS_CASES = prove
 (`!walkFuel fuel mode fe ctx prog dep kb e nest st kind out nest' next.
   source_actualCachedNestPos(SUC walkFuel)fuel mode fe ctx prog dep kb e nest st=
    INR((kind,out,nest'),next) ==>
   ?w middle.source_cachedCallWhnf(source_actualCachedKnot fuel mode fe)dep e st=INR(w,middle) /\
    ((~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w /\
      kind=SourceOrdinary /\
      out=(if source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))e then w else e) /\
      nest'=nest /\ next=middle) \/
     (?a b nd.source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w /\
      w=EForall a b /\ ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a /\
      source_actualCachedNestPos walkFuel fuel mode fe ctx prog(SUC dep)(SUC kb)
       (source_inst1(EFVar dep a)0 b)nest middle=INR((kind,nd,nest'),next) /\
      out=EForall a(source_abstract1 dep 0 nd)) \/
     (?i ty h.source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w /\
      getAppFn w=EFVar i ty /\ source_nestHoleAt ctx prog i=SOME h /\
      ALL(\x.~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))x)(getAppArgs w) /\
      LENGTH(getAppArgs w)+LENGTH(source_keyArgs(source_holeKey h))=source_nestArity ctx(source_keyName(source_holeKey h)) /\
      kind=(if i<source_hiAt ctx 0 then
       (if kb=0 then SourceRecursive(i-source_ctxNumParams ctx) else SourceReflexive(i-source_ctxNumParams ctx))
       else SourceInProgress) /\ out=w /\ nest'=nest /\ next=middle) \/
     (?n us.source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w /\
      getAppFn w=EConst n us /\ ~MEM n(source_ctxNames ctx) /\
      source_actualCachedNestCont fuel mode fe ctx(source_actualCachedNestPos walkFuel fuel mode fe ctx)
       prog kb n us(getAppArgs w)nest middle=INR((kind,nest'),next) /\ out=w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_NEST_POS;LET_DEF;LET_END_DEF] THEN
  ONCE_REWRITE_TAC[SOURCE_CACHED_BIND_RUN] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:kexpr`(X_CHOOSE_THEN `middle:source_cached_state`
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  ASM_CASES_TAC `~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)
   (source_hiAt ctx(LENGTH(prog:source_nest_hole list)))w` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[SOURCE_CACHED_PURE_RUN;PAIR_EQ] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC[`w:kexpr`;`middle:source_cached_state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `w:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[getAppFn;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_REQUIRE_RUN;
   SOURCE_CACHED_LIFT_RUN;SOURCE_UNWRAP_RUN;SOURCE_CACHED_THROW_NO_RUN;
   SOURCE_CACHED_PURE_RUN;PAIR_EQ;FST;SND] THENL
   [REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC[`EFVar a0 a1`;`middle:source_cached_state`] THEN
    ASM_REWRITE_TAC[getAppFn;getAppArgs] THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC[`EConst a0 a1`;`middle:source_cached_state`] THEN
    ASM_REWRITE_TAC[getAppFn;getAppArgs] THEN ASM_MESON_TAC[PAIR;FST;SND];
    STRUCT_CASES_TAC(ISPEC `getAppFn(a0:kexpr)`(cases "kexpr")) THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_REQUIRE_RUN;SOURCE_CACHED_LIFT_RUN;
     SOURCE_UNWRAP_RUN;SOURCE_CACHED_THROW_NO_RUN;SOURCE_CACHED_PURE_RUN;PAIR_EQ;FST;SND] THEN
    REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC[`EApp a0 a1`;`middle:source_cached_state`] THEN
    ASM_REWRITE_TAC[getAppFn;getAppArgs] THEN ASM_MESON_TAC[PAIR;FST;SND];
    REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC[`EForall a0 a1`;`middle:source_cached_state`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PAIR;FST;SND]]);;
let SOURCE_ACTUAL_CACHED_NEST_POS_SIMULATION = prove
 (`!walkFuel fuel mode env fe ctx prog dep kb e nest st kind out nest' next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_ctxFind ctx=Env_find env /\ source_frame dep e /\ source_cachedOK mode env st /\
   source_actualCachedNestPos walkFuel fuel mode fe ctx prog dep kb e nest st=INR((kind,out,nest'),next) ==>
   source_cachedOK mode env next /\ source_frame dep out /\
   source_fuelRuns(\f.source_nestPos(source_pureKnot mode f)env ctx walkFuel prog dep kb e nest)(kind,out,nest')`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_ACTUAL_CACHED_NEST_ZERO];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`walkFuel:num`;`fuel:num`;`mode:source_mode`;`fe:source_indexed_env`;`ctx:source_nest_ctx`;
   `prog:source_nest_hole list`;`dep:num`;`kb:num`;`e:kexpr`;`nest:source_nest_state`;`st:source_cached_state`;
   `kind:source_nest_kind`;`out:kexpr`;`nest':source_nest_state`;`next:source_cached_state`]SOURCE_ACTUAL_CACHED_NEST_POS_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:kexpr`(X_CHOOSE_THEN `middle:source_cached_state`
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\ source_frame dep w /\
   source_fuelRuns(\f.source_call_whnf(source_pureKnot mode f)env dep e)w` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC)) THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_NEST_POS_ORDINARY]];
    SUBGOAL_THEN `source_frame dep a /\ source_frame(SUC dep)(source_inst1(EFVar dep a)0 b)`
     STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS;SOURCE_FRAME_OPEN];ALL_TAC] THEN
    SUBGOAL_THEN `source_cachedOK mode env next /\ source_frame(SUC dep)nd /\
     source_fuelRuns(\f.source_nestPos(source_pureKnot mode f)env ctx walkFuel prog(SUC dep)(SUC kb)
      (source_inst1(EFVar dep a)0 b)nest)(kind,nd,nest')` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_FRAME_INFERRED_PI] THEN
    SUBGOAL_THEN `?f.source_call_whnf(source_pureKnot mode f)env dep e=INR w /\
     source_nestPos(source_pureKnot mode f)env ctx walkFuel prog(SUC dep)(SUC kb)
      (source_inst1(EFVar dep a)0 b)nest=INR(kind,nd,nest')` MP_TAC THENL
     [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
      ASM_REWRITE_TAC[SOURCE_ORIGINAL_NEST_POS_CORE_MONOTONE] THEN
      MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
      REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_THEN `f:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `f:num` THEN
      ASM_REWRITE_TAC[SOURCE_NEST_POS;LET_DEF;LET_END_DEF;SOURCE_BIND_INR;SOURCE_GUARD_RUN;
       SOURCE_BIND_SUCCESS;FST;SND]];
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `source_fuelRuns(\f.source_call_whnf(source_pureKnot mode f)env dep e)w` THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `f:num`) THEN EXISTS_TAC `f:num` THEN
    ASM_REWRITE_TAC[SOURCE_NEST_POS;LET_DEF;LET_END_DEF;SOURCE_BIND_INR] THEN
    STRUCT_CASES_TAC(ISPEC `w:kexpr`(cases "kexpr")) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[getAppFn;distinctness "kexpr";injectivity "kexpr"]) THEN
    ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN;FST;SND] THEN ASM_MESON_TAC[];
    SUBGOAL_THEN `source_cachedNestRecSim mode env(source_actualCachedNestPos walkFuel fuel mode fe ctx)
     (\f.source_nestPos(source_pureKnot mode f)env ctx walkFuel)` ASSUME_TAC THENL
     [REWRITE_TAC[SOURCE_CACHED_NEST_REC_SIM] THEN ASM_MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `source_cachedOK mode env next /\
     source_fuelRuns(\f.source_nestCont ctx(source_pureKnot mode f)env
      (source_nestPos(source_pureKnot mode f)env ctx walkFuel)prog kb n us(getAppArgs w)nest)(kind,nest')`
     STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_NEST_CONT_SIMULATION;SOURCE_ORIGINAL_NEST_POS_CORE_MONOTONE;
       SOURCE_FRAME_APP_ARGS];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `?f.source_call_whnf(source_pureKnot mode f)env dep e=INR w /\
     source_nestCont ctx(source_pureKnot mode f)env(source_nestPos(source_pureKnot mode f)env ctx walkFuel)
      prog kb n us(getAppArgs w)nest=INR(kind,nest')` MP_TAC THENL
     [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
      ASM_SIMP_TAC[SOURCE_NEST_CONT_CORE_MONOTONE;SOURCE_ORIGINAL_NEST_POS_CORE_MONOTONE] THEN
      MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
      REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_THEN `f:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `f:num` THEN
      ASM_REWRITE_TAC[SOURCE_NEST_POS;LET_DEF;LET_END_DEF;SOURCE_BIND_INR] THEN
      STRUCT_CASES_TAC(ISPEC `w:kexpr`(cases "kexpr")) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[getAppFn;distinctness "kexpr";injectivity "kexpr"]) THEN
      ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;FST;SND] THEN ASM_MESON_TAC[]]]);;
let source_actual_cached_nest_walk_theorems=[
 "SOURCE_ACTUAL_CACHED_NEST_POS_CASES",SOURCE_ACTUAL_CACHED_NEST_POS_CASES;
 "SOURCE_ACTUAL_CACHED_NEST_POS_SIMULATION",SOURCE_ACTUAL_CACHED_NEST_POS_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED NEST WALK VERIFIED] %s\n%!" name)source_actual_cached_nest_walk_theorems;;
