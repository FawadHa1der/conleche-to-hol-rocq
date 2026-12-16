"""Row 119 major conversion tactics from the successful diagnostic, without goal tracing."""

TACTICS = {
    'Source_cached_major_rescue': (
        'e31dfc1414615f9ea71c1c9e76e8a35541e6f8ace2884353ae0ca99faddbf379',
        [
            # SOURCE_CACHED_PROJ_NODES_EXACT
            (br'''  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PROJ_NODES;SOURCE_CACHED_BIND;
    SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND;MAP]);;''',
             br'''  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_PROJ_NODES;SOURCE_CACHED_BIND;
   SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND;MAP]);;'''),
            # SOURCE_CACHED_MAJOR_AFTER_SIMULATION
            (br'''  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  STRUCT_CASES_TAC(ISPEC `branch:source_major_branch` (cases "source_major_branch")) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_MAJOR_AFTER;SOURCE_MAJOR_AFTER;SOURCE_ETA_FAB_ARGS;
    SOURCE_INDEXED_TOWER_SLOTS;SOURCE_TOWER_SLOTS_ALL;SOURCE_INDEXED_AND_SLOTS;
    SOURCE_AND_RESCUE_SLOTS;SOURCE_CACHED_PROJ_NODES_EXACT;MAP;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn tm` (cases "kexpr")) THEN ASM_REWRITE_TAC[] THEN
  REPEAT(source_refinement_cond_tac THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_CACHED_BIND;SOURCE_CACHED_PURE;SOURCE_BIND_INR;
    LET_DEF;LET_END_DEF;FST;SND;MAP] THEN
  REPEAT(source_refinement_cond_tac THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[injectivity "sum";PAIR_EQ;SOURCE_FUEL_RUNS_PURE] THEN
  FIRST
   [DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN ASM_REWRITE_TAC[] THEN
    TRY(ASM_MESON_TAC[SOURCE_SCOPE_ALLOWED_FRAME]) THEN NO_TAC;
    DISCH_TAC THEN MATCH_MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;
      `r:source_cached_calls`;`d:num`;`tm:kexpr`;`major:kexpr`]
      SOURCE_CACHED_CHECKED_FABRICATION_SIMULATION) THEN
    EXISTS_TAC `st:source_cached_state` THEN ASM_REWRITE_TAC[] THEN NO_TAC]);;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_cachedMajorAfter mode r fe d branch rl cvj cnP tn cvT caps major tm st=INR(value,next)` THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_MAJOR_AFTER;SOURCE_CACHED_PROJ_NODES_EXACT;SOURCE_CACHED_BIND;
    SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND;MAP;SOURCE_MAJOR_AFTER;SOURCE_ETA_FAB_ARGS;
    SOURCE_INDEXED_TOWER_SLOTS;SOURCE_TOWER_SLOTS_ALL;SOURCE_INDEXED_AND_SLOTS;SOURCE_AND_RESCUE_SLOTS] THEN
  STRUCT_CASES_TAC(ISPEC `branch:source_major_branch`(cases "source_major_branch")) THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn tm`(cases "kexpr")) THEN ASM_REWRITE_TAC[] THEN
  REPEAT(source_refinement_cond_tac THEN ASM_REWRITE_TAC[]) THEN
  DISCH_TAC THEN
  ASM_MESON_TAC[SOURCE_CACHED_CHECKED_FABRICATION_SIMULATION;SOURCE_FUEL_RUNS_PURE;
    SOURCE_SCOPE_ALLOWED_FRAME;injectivity "sum";PAIR_EQ]);;'''),
            # SOURCE_KNOT_MAJOR_TYPED_WITNESSES
            (br'''  let io = `\fuel.source_call_inferio(source_pureKnot mode fuel)env d major` and
      whnf = `\fuel.source_call_whnf(source_pureKnot mode fuel)env d ty` and
      after = `\tm fuel.source_majorAfter mode(source_pureKnot mode fuel)env d
        branch rl cvj cnP tn cvT caps major tm` and
      rest = `\ty fuel.source_bind(source_call_whnf(source_pureKnot mode fuel)env d ty)
        (\tm.source_majorAfter mode(source_pureKnot mode fuel)env d
          branch rl cvj cnP tn cvT caps major tm)` in
  let inner th = GEN `ty:kexpr` (REWRITE_RULE
    [SOURCE_KNOT_PROOF_CALLS_MONOTONE;SOURCE_KNOT_MAJOR_AFTER_MONOTONE]
    (BETA_RULE(ISPECL [whnf;after] th))) in
  let outer = REWRITE_RULE[SOURCE_KNOT_PROOF_CALLS_MONOTONE;inner SOURCE_FUEL_MONOTONE_BIND]
    (BETA_RULE(ISPECL [io;rest] SOURCE_FUEL_RUNS_BIND)) in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MAJOR_TYPED;outer;
    inner SOURCE_FUEL_RUNS_BIND;RIGHT_EXISTS_AND_THM]);;''',
             br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MAJOR_TYPED] THEN
  SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_FUEL_MONOTONE_BIND;SOURCE_KNOT_PROOF_CALLS_MONOTONE;
   SOURCE_KNOT_MAJOR_AFTER_MONOTONE] THEN MESON_TAC[]);;'''),
            # SOURCE_CACHED_MAJOR_TYPED_SIMULATION
            (br'''  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CACHED_MAJOR_TYPED;SOURCE_CACHED_BIND_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `ty:kexpr` (X_CHOOSE_THEN `afterInfer:source_cached_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `tm:kexpr`
      (X_CHOOSE_THEN `afterWhnf:source_cached_state` (CONJUNCTS_THEN ASSUME_TAC)))))) THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;
    `major:kexpr`;`st:source_cached_state`;`ty:kexpr`;`afterInfer:source_cached_state`]
    SOURCE_CACHED_IO_RUN_LOCAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;
    `ty:kexpr`;`afterInfer:source_cached_state`;`tm:kexpr`;`afterWhnf:source_cached_state`]
    SOURCE_CACHED_WHNF_RUN_LOCAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`fe:source_indexed_env`;`r:source_cached_calls`;
    `d:num`;`branch:source_major_branch`;`rl:rec_rule`;`cvj:constant_val`;`cnP:num`;`tn:kname`;
    `cvT:constant_val`;`caps:ind_caps`;`major:kexpr`;`tm:kexpr`;`afterWhnf:source_cached_state`;
    `value:kexpr`;`next:source_cached_state`] SOURCE_CACHED_MAJOR_AFTER_SIMULATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_KNOT_MAJOR_TYPED_WITNESSES] THEN
  MAP_EVERY EXISTS_TAC [`ty:kexpr`;`tm:kexpr`] THEN ASM_REWRITE_TAC[]);;''',
             br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_MAJOR_TYPED;SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ty afterInfer tm afterWhnf.
   source_cachedCallIO r d major st=INR(ty,afterInfer) /\
   source_cachedCallWhnf r d ty afterInfer=INR(tm,afterWhnf) /\
   source_cachedMajorAfter mode r fe d branch rl cvj cnP tn cvT caps major tm afterWhnf=INR(value,next)`
   (X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `afterInfer:source_cached_state`
    (X_CHOOSE_THEN `tm:kexpr`(X_CHOOSE_THEN `afterWhnf:source_cached_state` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterInfer /\ source_frame d ty /\
   source_fuelRuns(\fuel.source_call_inferio(source_pureKnot mode fuel)env d major)ty`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_IO_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterWhnf /\ source_frame d tm /\
   source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d ty)tm`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_CACHED_MAJOR_AFTER_SIMULATION;SOURCE_KNOT_MAJOR_TYPED_WITNESSES]);;'''),
            # SOURCE_CACHED_MAJOR_TO_CTOR_SIMULATION
            (br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedIsCtorApp fe major=source_isCtorApp env major` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_MAJOR_GUARDS_EQ];ALL_TAC] THEN
  UNDISCH_TAC `source_cachedMajorToCtor mode r fe d recName rules major st=INR(value,next)` THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_MAJOR_TO_CTOR;GSYM SOURCE_MAJOR_CONVERSION_REFERENCE;SOURCE_MAJOR_CONVERSION] THEN
  REPEAT(FIRST[source_refinement_cond_tac;source_refinement_match_case_tac] THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE]) THEN
  FIRST
   [DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    DISCH_TAC THEN MATCH_MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;
      `fe:source_indexed_env`;`r:source_cached_calls`;`d:num`]
      SOURCE_CACHED_MAJOR_TYPED_SIMULATION) THEN
    EXISTS_TAC `st:source_cached_state` THEN ASM_REWRITE_TAC[] THEN NO_TAC]);;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedIsCtorApp fe major=source_isCtorApp env major` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_MAJOR_GUARDS_EQ];ALL_TAC] THEN
  UNDISCH_TAC `source_cachedMajorToCtor mode r fe d recName rules major st=INR(value,next)` THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_MAJOR_TO_CTOR;GSYM SOURCE_MAJOR_CONVERSION_REFERENCE;SOURCE_MAJOR_CONVERSION] THEN
  REPEAT(FIRST[source_refinement_cond_tac;source_refinement_match_case_tac] THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE]) THEN
  DISCH_TAC THEN ASM_MESON_TAC[SOURCE_CACHED_MAJOR_TYPED_SIMULATION]);;'''),
            # SOURCE_CACHED_PREPARE_MAJOR_SIMULATION
            (br'''  let ctor = `\fuel.source_majorToCtor mode(source_pureKnot mode fuel)env d recName rules major` and
      early = `\fuel.if source_isStrLit major then INR major else
        source_majorToCtor mode(source_pureKnot mode fuel)env d recName rules major` and
      kcase = `\x fuel.if source_isCtorApp env x then
        source_litMajorToCtor(source_pureKnot mode fuel)env d x else INR x` and
      ecase = `\x fuel.if source_isCtorApp env x then INR x else
        source_bind(source_call_whnf(source_pureKnot mode fuel)env d x)(\y.
         source_bind(source_litMajorToCtor(source_pureKnot mode fuel)env d y)(\z.
          source_majorToCtor mode(source_pureKnot mode fuel)env d recName rules z))` and
      whnf = `\fuel.source_call_whnf(source_pureKnot mode fuel)env d x` and
      rest = `\y fuel.source_bind(source_litMajorToCtor(source_pureKnot mode fuel)env d y)(\z.
        source_majorToCtor mode(source_pureKnot mode fuel)env d recName rules z)` and
      literal = `\fuel.source_litMajorToCtor(source_pureKnot mode fuel)env d y` and
      last = `\z fuel.source_majorToCtor mode(source_pureKnot mode fuel)env d recName rules z` in
  let bind p k facts th = REWRITE_RULE facts (BETA_RULE(ISPECL [p;k] th)) in
  let inner th = GEN `y:kexpr` (bind literal last [SOURCE_KNOT_MAJOR_AND_LITERAL_MONOTONE] th) in
  let middle th = GEN `x:kexpr` (bind whnf rest
    [SOURCE_KNOT_PROOF_CALLS_MONOTONE;inner SOURCE_FUEL_MONOTONE_BIND] th) in
  let simp = [SOURCE_KNOT_MAJOR_AND_LITERAL_MONOTONE;SOURCE_FUEL_MONOTONE_PURE] in
  let params = [`mode:source_mode`;`env:kenv`;`fe:source_indexed_env`;`r:source_cached_calls`;`d:num`] in
  let via_ctor a s v t = SPECL (params @ [`recName:kname`;`rules:rec_rule list`;a;s;v;t])
    SOURCE_CACHED_MAJOR_TO_CTOR_SIMULATION in
  let via_lit a s v t = SPECL (a::(params @ [s;v;t])) SOURCE_CACHED_MAJOR_LITERAL_SIMULATION in
  let first = via_ctor `major:kexpr` `st:source_cached_state` `x:kexpr` `sx:source_cached_state` in
  let pick x sx next = X_CHOOSE_THEN x (X_CHOOSE_THEN sx (CONJUNCTS_THEN2 ASSUME_TAC next)) in
  let stage = pick `x:kexpr` `sx:source_cached_state` MP_TAC in
  let pure = DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[] in
  let finish =
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `x:kexpr` THEN ASM_REWRITE_TAC[SOURCE_FUEL_RUNS_PURE] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!e.source_indexedIsCtorApp fe e=source_isCtorApp env e` ASSUME_TAC THENL
   [MP_TAC(SPECL [`fe:source_indexed_env`;`env:kenv`] SOURCE_INDEXED_MAJOR_GUARDS_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);ALL_TAC] THEN
  UNDISCH_TAC `source_cachedPrepareMajor mode r fe d recName rules major st=INR(value,next)` THEN
  ASM_CASES_TAC `source_recRuleK rules` THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PREPARE_MAJOR;SOURCE_PREPARE_MAJOR] THENL
   [SUBGOAL_THEN `!x.source_fuelMonotone(\fuel.if source_isCtorApp env x then
      source_litMajorToCtor(source_pureKnot mode fuel)env d x else INR x)`
      (fun mono -> REWRITE_TAC[bind ctor kcase (mono::simp) SOURCE_FUEL_RUNS_BIND;
        SOURCE_CACHED_BIND_RUN]) THENL
     [GEN_TAC THEN ASM_CASES_TAC `source_isCtorApp env x` THEN ASM_REWRITE_TAC simp;ALL_TAC] THEN
    DISCH_THEN stage THEN MP_TAC first THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_CASES_TAC `source_isCtorApp env x` THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE] THENL
     [DISCH_TAC THEN MP_TAC(via_lit `x:kexpr` `sx:source_cached_state`
       `value:kexpr` `next:source_cached_state`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN finish;
      pure THEN finish];
    SUBGOAL_THEN `source_fuelMonotone(\fuel.if source_isStrLit major then INR major else
      source_majorToCtor mode(source_pureKnot mode fuel)env d recName rules major)`
      ASSUME_TAC THENL
     [ASM_CASES_TAC `source_isStrLit major` THEN ASM_REWRITE_TAC simp;ALL_TAC] THEN
    SUBGOAL_THEN `!x.source_fuelMonotone(\fuel.if source_isCtorApp env x then INR x else
      source_bind(source_call_whnf(source_pureKnot mode fuel)env d x)(\y.
        source_bind(source_litMajorToCtor(source_pureKnot mode fuel)env d y)(\z.
          source_majorToCtor mode(source_pureKnot mode fuel)env d recName rules z)))`
      ASSUME_TAC THENL
     [GEN_TAC THEN ASM_CASES_TAC `source_isCtorApp env x` THEN
      ASM_REWRITE_TAC[middle SOURCE_FUEL_MONOTONE_BIND;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
    POP_ASSUM(fun m -> POP_ASSUM(fun e ->
      REWRITE_TAC[bind early ecase [m;e] SOURCE_FUEL_RUNS_BIND;SOURCE_CACHED_BIND_RUN])) THEN
    DISCH_THEN stage THEN
    SUBGOAL_THEN `source_cachedOK mode env sx /\ source_frame d x /\
      source_fuelRuns(\fuel.if source_isStrLit major then INR major else
        source_majorToCtor mode(source_pureKnot mode fuel)env d recName rules major)x`
      STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(if source_isStrLit major then source_cachedPure major
        else source_cachedMajorToCtor mode r fe d recName rules major)st=INR(x,sx)` THEN
      ASM_CASES_TAC `source_isStrLit major` THEN
      ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE] THENL
       [pure;DISCH_TAC THEN MP_TAC first THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
    ASM_CASES_TAC `source_isCtorApp env x` THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE;SOURCE_CACHED_BIND_RUN;
      middle SOURCE_FUEL_RUNS_BIND;inner SOURCE_FUEL_RUNS_BIND] THENL
     [pure THEN finish;ALL_TAC] THEN
    DISCH_THEN(pick `y:kexpr` `sy:source_cached_state`
      (pick `z:kexpr` `sz:source_cached_state` ASSUME_TAC)) THEN
    MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;`x:kexpr`;
      `sx:source_cached_state`;`y:kexpr`;`sy:source_cached_state`] SOURCE_CACHED_WHNF_RUN_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(via_lit `y:kexpr` `sy:source_cached_state` `z:kexpr` `sz:source_cached_state`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(via_ctor `z:kexpr` `sz:source_cached_state` `value:kexpr` `next:source_cached_state`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN finish THEN
    ASM_REWRITE_TAC[middle SOURCE_FUEL_RUNS_BIND;inner SOURCE_FUEL_RUNS_BIND] THEN
    EXISTS_TAC `y:kexpr` THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `z:kexpr` THEN ASM_REWRITE_TAC[]]);;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!e.source_indexedIsCtorApp fe e=source_isCtorApp env e` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_MAJOR_GUARDS_EQ];ALL_TAC] THEN
  UNDISCH_TAC `source_cachedPrepareMajor mode r fe d recName rules major st=INR(value,next)` THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PREPARE_MAJOR;SOURCE_PREPARE_MAJOR] THEN
  ASM_CASES_TAC `source_recRuleK rules` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_FUEL_MONOTONE_BIND;SOURCE_KNOT_MAJOR_AND_LITERAL_MONOTONE;
    SOURCE_KNOT_PROOF_CALLS_MONOTONE;SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_RUNS_PURE] THEN
  REWRITE_TAC[SOURCE_CACHED_BIND_RUN] THEN REPEAT STRIP_TAC THEN
  REPEAT(source_refinement_cond_tac THEN ASM_REWRITE_TAC[]) THEN
  ASM_MESON_TAC[SOURCE_CACHED_MAJOR_TO_CTOR_SIMULATION;SOURCE_CACHED_MAJOR_LITERAL_SIMULATION;
    SOURCE_CACHED_WHNF_RUN_LOCAL;SOURCE_CACHED_PURE_RUN]);;'''),
        ],
    ),
}
