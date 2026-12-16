"""Reversible HOL Light tactic replacements for the core loop in row 127.

The first seven proofs use the isolated loop diagnostic tactics without
debug output. The memo wrapper specializes the same theorem as row 114.
"""

import hol_core_option_tactics

UNIT = 'Source_cached_core_loop'
TACTICS = {
    UNIT: (
        '5b632fc439ec2a638496f5422f9e0e87053f8f51ce982722d5b9fc22a3997afa',
        hol_core_option_tactics.TACTICS[UNIT][1] + [
            # SOURCE_KNOT_PROJECTION_PARTS_MONOTONE
            (br'''  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN ASM_CASES_TAC `cheap:bool` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_ACCEPT_TAC(REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
       (SPEC `SourceMemoCore T` SOURCE_KNOT_UNARY_FAMILY_MONOTONE));
      MATCH_ACCEPT_TAC(REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
       (SPEC `SourceMemoWhnf` SOURCE_KNOT_UNARY_FAMILY_MONOTONE))];
    REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
    MESON_TAC[SOURCE_REDUCE_PROJ_CORE_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]]);;''',
             br'''  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN COND_CASES_TAC THEN
    ASM_MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
    MESON_TAC[SOURCE_REDUCE_PROJ_CORE_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]]);;'''),
            # SOURCE_CORE_PROJECTION_MISS_FUEL
            (br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\fuel.if cheap then source_call_whnfcore(source_pureKnot mode fuel)T env d pe
    else source_call_whnf(source_pureKnot mode fuel)env d pe`;
    `\fuel.source_reduceProjCore mode(source_pureKnot mode fuel)env d sn i c`;
    `c:kexpr`;`NONE:kexpr option`]SOURCE_FUEL_RUNS_COMMON) THEN
  ASM_REWRITE_TAC[SOURCE_KNOT_PROJECTION_PARTS_MONOTONE] THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN EXISTS_TAC `SUC fuel` THEN
  ASM_REWRITE_TAC[SOURCE_KNOT_CORE_SLOT;SOURCE_WHNF_CORE_BODY;SOURCE_BIND_INR]);;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\fuel.if cheap then source_call_whnfcore(source_pureKnot mode fuel)T env d pe
    else source_call_whnf(source_pureKnot mode fuel)env d pe`;
    `\fuel.source_reduceProjCore mode(source_pureKnot mode fuel)env d sn i c`;
    `c:kexpr`;`NONE:kexpr option`]SOURCE_FUEL_RUNS_COMMON) THEN
  ASM_REWRITE_TAC[SOURCE_KNOT_PROJECTION_PARTS_MONOTONE] THEN
  DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `SUC fuel` THEN
  ASM_REWRITE_TAC[SOURCE_KNOT_CORE_SLOT;SOURCE_WHNF_CORE_BODY;SOURCE_BIND_INR]);;'''),
            # SOURCE_CORE_PROJECTION_CONTINUE_FUEL
            (br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\fuel.if cheap then source_call_whnfcore(source_pureKnot mode fuel)T env d pe
    else source_call_whnf(source_pureKnot mode fuel)env d pe`;
    `\fuel.source_reduceProjCore mode(source_pureKnot mode fuel)env d sn i c`;
    `\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d reduct`;
    `c:kexpr`;`SOME(reduct:kexpr)`;`value:kexpr`]SOURCE_FUEL_RUNS_THREE) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_PROJECTION_PARTS_MONOTONE] THEN
    MATCH_ACCEPT_TAC(REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
      (SPEC `SourceMemoCore cheap` SOURCE_KNOT_UNARY_FAMILY_MONOTONE));
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN EXISTS_TAC `SUC fuel` THEN
    ASM_REWRITE_TAC[SOURCE_KNOT_CORE_SLOT;SOURCE_WHNF_CORE_BODY;SOURCE_BIND_INR]]);;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\fuel.if cheap then source_call_whnfcore(source_pureKnot mode fuel)T env d pe
    else source_call_whnf(source_pureKnot mode fuel)env d pe`;
    `\fuel.source_reduceProjCore mode(source_pureKnot mode fuel)env d sn i c`;
    `\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d reduct`;
    `c:kexpr`;`SOME(reduct:kexpr)`;`value:kexpr`]SOURCE_FUEL_RUNS_THREE) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_PROJECTION_PARTS_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `SUC fuel` THEN
    ASM_REWRITE_TAC[SOURCE_KNOT_CORE_SLOT;SOURCE_WHNF_CORE_BODY;SOURCE_BIND_INR]]);;'''),
            # SOURCE_CACHED_CORE_PROJECTION_STEP
            (br'''  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth (CONJUNCTS inputs) in
    let frame = [SOURCE_FRAME;SOURCE_WSCOPED;SOURCE_BVARBOUND;SOURCE_LEAVES_BOUNDED;SOURCE_FVARLEAVES] in
    let framed = EQ_MP (SYM(REWRITE_CONV frame `source_frame d pe`)) (REWRITE_RULE frame (f 4)) in
    let both = REWRITE_RULE[SOURCE_CACHED_CORE_STEP;SOURCE_CACHED_BIND_RUN] (f 5) in
    let take x y then_part = X_CHOOSE_THEN x (X_CHOOSE_THEN y then_part) in
    take `c:kexpr` `afterScrutinee:source_cached_state` (fun parts ->
      let scrutinee,rest = CONJ_PAIR parts in
      let proceed worked =
        let ready,tail = CONJ_PAIR worked in
        let frame_c,fuel = CONJ_PAIR tail in
        take `answer:kexpr option` `afterProjection:source_cached_state` (fun result ->
          let projection,run = CONJ_PAIR result in
          let args fact = [f 0;ready;f 2;f 3;frame_c;fact] in
          let good,more = CONJ_PAIR(call SOURCE_CACHED_PROJECTION_SIMULATION (args projection)) in
          let second = CONJUNCT2 more in
          let finish eq =
            let step,state = CONJ_PAIR(REWRITE_RULE[eq;SOURCE_CACHED_PURE_RUN] run) in
            REWRITE_TAC[step;state;good;SOURCE_CACHED_STEP_FRAME;SOURCE_ORIGINAL_CORE_STEP_RESULT] in
          let miss eq =
            finish eq THEN REWRITE_TAC[f 4] THEN
            (ACCEPT_TAC(call SOURCE_CORE_PROJECTION_MISS_FUEL [fuel;SUBS [eq] second])) in
          let hit eq =
            let out_frame = CONJUNCT2(call SOURCE_CACHED_PROJECTION_OUTPUT_FRAME
              (args (SUBS [eq] projection))) in
            let resume = `source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d reduct)out` in
            let cont = call SOURCE_CORE_PROJECTION_CONTINUE_FUEL [fuel;SUBS [eq] second;ASSUME resume] in
            finish eq THEN REWRITE_TAC[out_frame] THEN
            (ACCEPT_TAC(GEN `out:kexpr` (DISCH resume cont))) in
          DISJ_CASES_THEN2 miss (X_CHOOSE_THEN `reduct:kexpr` hit)
            (ISPEC `answer:kexpr option` (cases "option"))) rest in
      let solve th flag =
        REWRITE_TAC[flag] THEN ACCEPT_TAC(call th [f 0;f 1;framed;REWRITE_RULE[flag] scrutinee]) in
      SUBGOAL_THEN `source_cachedOK mode env afterScrutinee /\ source_frame d c /\
        source_fuelRuns(\fuel.if cheap then source_call_whnfcore(source_pureKnot mode fuel)T env d pe
          else source_call_whnf(source_pureKnot mode fuel)env d pe)c` proceed THEN
      (DISJ_CASES_THEN2 (solve SOURCE_CACHED_CORE_RUN_LOCAL) (solve SOURCE_CACHED_WHNF_RUN_LOCAL)
        (SPEC `cheap:bool` BOOL_CASES_AX))) both));;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d pe` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED;SOURCE_BVARBOUND;SOURCE_LEAVES_BOUNDED;SOURCE_FVARLEAVES];ALL_TAC] THEN
  SUBGOAL_THEN `?c afterScrutinee answer afterProjection.
   (if cheap then source_cachedCallWhnfCore r T d pe st else source_cachedCallWhnf r d pe st)=INR(c,afterScrutinee) /\
   source_cachedReduceProjection mode r fe d sn i c afterScrutinee=INR(answer,afterProjection) /\
   (match answer with SOME reduct->source_cachedPure(SourceCachedWhnfContinue reduct)afterProjection
    | NONE->source_cachedPure(SourceCachedWhnfDone(EProj sn i pe))afterProjection)=INR(step,next)`
   (X_CHOOSE_THEN `c:kexpr`(X_CHOOSE_THEN `afterScrutinee:source_cached_state`
    (X_CHOOSE_THEN `answer:kexpr option`(X_CHOOSE_THEN `afterProjection:source_cached_state` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_CORE_STEP;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterScrutinee /\ source_frame d c /\
   source_fuelRuns(\fuel.if cheap then source_call_whnfcore(source_pureKnot mode fuel)T env d pe
     else source_call_whnf(source_pureKnot mode fuel)env d pe)c` STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `cheap:bool` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_CACHED_CORE_RUN_LOCAL;SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterProjection /\
   source_fuelRuns(\fuel.source_reduceProjCore mode(source_pureKnot mode fuel)env d sn i c)answer /\
   (!out.answer=SOME out ==> source_frame d out)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_PROJECTION_SIMULATION;SOURCE_CACHED_PROJECTION_OUTPUT_FRAME];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `answer:kexpr option`(cases "option")) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_STEP_FRAME;SOURCE_ORIGINAL_CORE_STEP_RESULT] THEN
  ASM_MESON_TAC[SOURCE_CORE_PROJECTION_MISS_FUEL;SOURCE_CORE_PROJECTION_CONTINUE_FUEL]);;'''),
            # SOURCE_CACHED_CORE_STEP_SIMULATION
            (br'''  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  let inputs run = REPEAT GEN_TAC THEN DISCH_THEN(fun fields -> run (List.nth(CONJUNCTS fields))) in
  let plain = inputs (fun f ->
    let step,state = CONJ_PAIR(REWRITE_RULE[SOURCE_CACHED_CORE_STEP;SOURCE_CACHED_PURE_RUN] (f 8)) in
    REWRITE_TAC[step;state;f 1;f 7;SOURCE_CACHED_STEP_FRAME;SOURCE_ORIGINAL_CORE_STEP_RESULT;SOURCE_FUEL_RUNS] THEN
    EXISTS_TAC `SUC 0` THEN REWRITE_TAC[SOURCE_KNOT_CORE_SLOT;SOURCE_WHNF_CORE_BODY]) in
  let app = inputs (fun f ->
    let lift = SPEC (rand(concl(f 7))) MKAPPN_GETAPP in
    let head,tail = CONJ_PAIR(REWRITE_RULE[SOURCE_FRAME_MKAPPN] (SUBS [SYM lift] (f 7))) in
    let both = REWRITE_RULE[SOURCE_CACHED_CORE_STEP;SOURCE_CACHED_BIND_RUN] (f 8) in
    X_CHOOSE_THEN `v:kexpr` (X_CHOOSE_THEN `interim:source_cached_state` (fun parts ->
      let first,rest = CONJ_PAIR parts in
      let ready,valid = CONJ_PAIR(call SOURCE_CACHED_CORE_RUN_LOCAL [f 0;f 1;head;first]) in
      let frame,fuel = CONJ_PAIR valid in
      let result = call SOURCE_CACHED_WHNF_APP_SIMULATION
        [f 0;ready;f 2;f 3;f 4;f 5;f 6;frame;tail;fuel;rest] in
      ACCEPT_TAC(REWRITE_RULE[MKAPPN_GETAPP] result))) both) in
  let project = inputs (fun f ->
    ACCEPT_TAC(call SOURCE_CACHED_CORE_PROJECTION_STEP [f 0;f 1;f 2;f 3;f 7;f 8])) in
  let local_let = inputs (fun f ->
    let parts = List.nth(CONJUNCTS(REWRITE_RULE[SOURCE_FRAME_LET_PARTS] (f 7))) in
    let framed = call SOURCE_FRAME_INSTANTIATE [parts 2;parts 3;parts 4;parts 1] in
    let step,state = CONJ_PAIR(REWRITE_RULE[SOURCE_CACHED_CORE_STEP;SOURCE_CACHED_INST_ONE;
      SOURCE_CACHED_BIND;SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND;injectivity "sum";PAIR_EQ] (f 8)) in
    REWRITE_TAC[SYM step;SYM state;f 1;framed;SOURCE_CACHED_STEP_FRAME;SOURCE_ORIGINAL_CORE_STEP_RESULT;
      SOURCE_FUEL_RUNS] THEN GEN_TAC THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN
    EXISTS_TAC `SUC fuel` THEN ASM_REWRITE_TAC[SOURCE_KNOT_CORE_SLOT;SOURCE_WHNF_CORE_BODY]) in
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr` (cases "kexpr")) THENL
   [REWRITE_TAC[SOURCE_CACHED_CORE_STEP;SOURCE_CACHED_THROW;distinctness "sum"];
    plain;plain;plain;app;plain;plain;local_let;plain;project]);;''',
             br'''  GEN_TAC THEN ASM_CASES_TAC `?f a.e=EApp f a` THENL
   [UNDISCH_TAC `?f a.e=EApp f a` THEN
    DISCH_THEN(X_CHOOSE_THEN `f:kexpr`(X_CHOOSE_THEN `a:kexpr` SUBST_ALL_TAC)) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `source_frame d(getAppFn(EApp f a)) /\ ALL(source_frame d)(getAppArgs(EApp f a))`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
    SUBGOAL_THEN `?v interim.source_cachedCallWhnfCore r cheap d(getAppFn(EApp f a))st=INR(v,interim) /\
     source_cachedWhnfApp(getAppArgs(EApp f a))mode r fe d v interim=INR(step,next)`
     (X_CHOOSE_THEN `v:kexpr`(X_CHOOSE_THEN `interim:source_cached_state` STRIP_ASSUME_TAC)) THENL
     [ASM_MESON_TAC[SOURCE_CACHED_CORE_STEP;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
    SUBGOAL_THEN `source_cachedOK mode env interim /\ source_frame d v /\
     source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d(getAppFn(EApp f a)))v`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_CORE_RUN_LOCAL];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_CACHED_WHNF_APP_SIMULATION;MKAPPN_GETAPP];ALL_TAC] THEN
  ASM_CASES_TAC `?sn i pe.e=EProj sn i pe` THENL
   [UNDISCH_TAC `?sn i pe.e=EProj sn i pe` THEN
    DISCH_THEN(X_CHOOSE_THEN `sn:kname`(X_CHOOSE_THEN `i:num`(X_CHOOSE_THEN `pe:kexpr` SUBST_ALL_TAC))) THEN
    MESON_TAC[SOURCE_CACHED_CORE_PROJECTION_STEP];ALL_TAC] THEN
  ASM_CASES_TAC `?A v body.e=ELet A v body` THENL
   [UNDISCH_TAC `?A v body.e=ELet A v body` THEN
    DISCH_THEN(X_CHOOSE_THEN `A:kexpr`(X_CHOOSE_THEN `v:kexpr`(X_CHOOSE_THEN `body:kexpr` SUBST_ALL_TAC))) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_CORE_STEP;SOURCE_CACHED_INST_ONE;SOURCE_CACHED_BIND;
      SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND;injectivity "sum";PAIR_EQ] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_STEP_FRAME;SOURCE_ORIGINAL_CORE_STEP_RESULT] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_FRAME_LET_PARTS;SOURCE_FRAME_INSTANTIATE];ALL_TAC] THEN
    X_GEN_TAC `out:kexpr` THEN REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN
    EXISTS_TAC `SUC fuel` THEN ASM_REWRITE_TAC[SOURCE_KNOT_CORE_SLOT;SOURCE_WHNF_CORE_BODY];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_CORE_STEP;SOURCE_CACHED_THROW;distinctness "sum";SOURCE_CACHED_PURE_RUN] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_STEP_FRAME;SOURCE_ORIGINAL_CORE_STEP_RESULT;SOURCE_FUEL_RUNS] THEN
  EXISTS_TAC `SUC 0` THEN REWRITE_TAC[SOURCE_KNOT_CORE_SLOT;SOURCE_WHNF_CORE_BODY]);;'''),
            # SOURCE_CACHED_CORE_LOOP_SIMULATION
            (br'''  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_CACHED_CORE_LOOP;SOURCE_CACHED_THROW;distinctness "sum"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN POP_ASSUM(fun ih -> DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let both = REWRITE_RULE[SOURCE_CACHED_CORE_LOOP;SOURCE_CACHED_BIND_RUN] (f 8) in
    X_CHOOSE_THEN `step:source_cached_whnf_step` (X_CHOOSE_THEN `interim:source_cached_state` (fun parts ->
      let first,rest = CONJ_PAIR parts in
      let ready,valid = CONJ_PAIR(call SOURCE_CACHED_CORE_STEP_SIMULATION
        [f 0;f 1;f 2;f 3;f 4;f 5;f 6;f 7;first]) in
      let split eq = CONJ_PAIR(REWRITE_RULE[eq;SOURCE_CACHED_STEP_FRAME;SOURCE_ORIGINAL_CORE_STEP_RESULT] valid) in
      let finish eq =
        let frame,fuel = split eq in
        let answer,state = CONJ_PAIR(REWRITE_RULE[eq;SOURCE_CACHED_PURE_RUN] rest) in
        REWRITE_TAC[answer;state;ready;frame;fuel] in
      let advance eq =
        let frame,pass = split eq in
        let good,result = CONJ_PAIR(call ih [f 0;ready;f 2;f 3;f 4;f 5;f 6;frame;REWRITE_RULE[eq] rest]) in
        let framed,fuel = CONJ_PAIR result in
        ACCEPT_TAC(CONJ good (CONJ framed (MATCH_MP pass fuel))) in
      DISJ_CASES_THEN2 (X_CHOOSE_THEN `v:kexpr` finish) (X_CHOOSE_THEN `reduct:kexpr` advance)
        (ISPEC `step:source_cached_whnf_step` (cases "source_cached_whnf_step")))) both)));;''',
             br'''  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_CACHED_CORE_LOOP;SOURCE_CACHED_THROW;distinctness "sum"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?step interim.source_cachedCoreStep mode r fe cheap d e st=INR(step,interim) /\
   (match step with SourceCachedWhnfDone v->source_cachedPure v interim
    | SourceCachedWhnfContinue reduct->source_cachedCoreLoop n mode r fe cheap d reduct interim)=INR(value,next)`
   (X_CHOOSE_THEN `step:source_cached_whnf_step`(X_CHOOSE_THEN `interim:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_CORE_LOOP;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env interim /\ source_cachedStepFrame d step /\
   source_originalCoreStepResult mode env cheap d e step` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_CORE_STEP_SIMULATION];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `step:source_cached_whnf_step`(cases "source_cached_whnf_step")) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_STEP_FRAME;SOURCE_ORIGINAL_CORE_STEP_RESULT;SOURCE_CACHED_PURE_RUN]) THEN
  ASM_MESON_TAC[]);;'''),
            # SOURCE_CACHED_CORE_BODY_SIMULATION
            (br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_CORE_BODY] THEN DISCH_THEN(fun inputs ->
    let ready,rest = CONJ_PAIR(MATCH_MP SOURCE_CACHED_CORE_LOOP_SIMULATION inputs) in
    let frame,run = CONJ_PAIR rest in
    REWRITE_TAC[ready;frame] THEN
    X_CHOOSE_THEN `fuel:num` (fun fact ->
      let zero eq = CONTR_TAC(REWRITE_RULE[eq;SOURCE_KNOT_ZERO_NEVER_CORES] fact) in
      let next eq = EXISTS_TAC `n:num` THEN ACCEPT_TAC(REWRITE_RULE[eq;SOURCE_KNOT_CORE_SLOT] fact) in
      DISJ_CASES_THEN2 zero (X_CHOOSE_THEN `n:num` next) (SPEC `fuel:num` num_CASES))
      (REWRITE_RULE[SOURCE_FUEL_RUNS] run)));;''',
             br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_CORE_BODY] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d e)value`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_CORE_LOOP_SIMULATION];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC
   `source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d e)value` THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN
  MP_TAC(SPEC `fuel:num`num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THEN
  ASM_MESON_TAC[SOURCE_KNOT_ZERO_NEVER_CORES;SOURCE_KNOT_CORE_SLOT]);;'''),
            # SOURCE_CACHED_MEMO_CORE
            (br'''  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth (CONJUNCTS inputs) in
    let memo = REWRITE_RULE[SOURCE_CACHED_UNARY_PURE;SOURCE_CACHED_UNARY_BODY]
      (SPECL [`SourceMemoCore cheap`;`mode:source_mode`;`env:kenv`;
        `source_cachedCoreBody mode r fe cheap`;`d:num`;`e:kexpr`;`st:source_cached_state`;
        `value:kexpr`;`next:source_cached_state`] SOURCE_CACHED_MEMO_UNARY_FROM_BODY) in
    MATCH_MP_TAC memo THEN REPEAT CONJ_TAC THENL
     [ACCEPT_TAC (f 0);ACCEPT_TAC (f 1);ACCEPT_TAC (f 2);ACCEPT_TAC (f 3);
      ACCEPT_TAC (f 7);ACCEPT_TAC (f 8);
      REPEAT GEN_TAC THEN DISCH_THEN(fun run ->
        let ok,more = CONJ_PAIR(MATCH_MP SOURCE_CACHED_CORE_BODY_SIMULATION
          (end_itlist CONJ [f 4;f 7;f 5;f 6;f 0;f 1;f 2;f 8;run])) in
        ACCEPT_TAC(CONJ ok (CONJUNCT2 more)));
      ACCEPT_TAC (f 9)]));;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`SourceMemoCore cheap`;`mode:source_mode`;`env:kenv`;
    `source_cachedCoreBody mode r fe cheap`;`d:num`;`e:kexpr`;`st:source_cached_state`;
    `value:kexpr`;`next:source_cached_state`]SOURCE_CACHED_MEMO_UNARY_FROM_BODY) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_UNARY_PURE;SOURCE_CACHED_UNARY_BODY] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_CORE_BODY_SIMULATION];MESON_TAC[]]);;'''),
        ]),
}
