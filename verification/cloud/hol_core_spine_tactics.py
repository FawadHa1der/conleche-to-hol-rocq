"""Reversible HOL proof edits for rows 123–126 from the core-E diagnostic.

Each pair is (replay tactic, archived tactic). The shared lexer pass later
inserts the original trial's spacing into source and observer quotations.
"""

import hol_core_option_tactics

# Preserve the earlier row 126 option annotation before replacing the enclosing proof.
OPTION = hol_core_option_tactics.TACTICS["Source_cached_core_spine"][1]

TACTICS = {
    'Source_cached_iota_selected': (
        'de12188531a50f81b1f06c89f2eaa90a61909c31a754f3b926f7c0f84f9c5f78',
        [
            # SOURCE_CACHED_IOTA_SELECTED_SIMULATION
            (br'''  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  let take x y next = X_CHOOSE_THEN x (X_CHOOSE_THEN y next) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth (CONJUNCTS inputs) in
    let stored = CONJUNCT1(MATCH_MP SOURCE_SELECTED_RULE_STORED (f 6)) in
    let start = REWRITE_RULE[SOURCE_CACHED_IOTA_SELECTED;SOURCE_CACHED_BIND_RUN] (f 11) in
    take `ok:bool` `afterCheck:source_cached_state` (fun check ->
      let good,run = CONJ_PAIR(call SOURCE_CACHED_FIRE_CHECK_SIMULATION
        [f 0;f 1;f 2;f 3;f 4;f 5;stored;f 7;f 8;f 9;f 10;CONJUNCT1 check]) in
      let after flag = REWRITE_RULE[flag;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN]
        (CONJUNCT2 check) in
      let finish flag state result =
        X_CHOOSE_THEN `fuel:num` (fun step ->
          REWRITE_TAC[result;state;SOURCE_FUEL_RUNS] THEN
          EXISTS_TAC `fuel:num` THEN REWRITE_TAC[step;SOURCE_BIND_INR])
          (REWRITE_RULE[flag;SOURCE_FUEL_RUNS] run) in
      let yes flag =
        take `rhs:kexpr` `afterRead:source_cached_state` (fun read ->
          let ready,exists_rule = CONJ_PAIR(call SOURCE_CACHED_RULE_AT_CORRECT
            [good;f 2;CONJUNCT1 read]) in
          let identify th =
            let found,rest = CONJ_PAIR th in
            let lookup,value = CONJ_PAIR rest in
            let same = CONJUNCTS(REWRITE_RULE[injectivity "option";injectivity "constant_info"]
              (TRANS (SYM found) (f 5))) in
            let rule = REWRITE_RULE[injectivity "option"]
              (TRANS (SYM (SUBS same lookup)) (f 6)) in
            let actual = SUBS (rule::same) value in
            finish flag ready (SUBS [actual] (CONJUNCT2 read)) in
          take `cv1:constant_val` `mi1:num` (take `rp1:num` `rules1:rec_rule list`
            (X_CHOOSE_THEN `rl1:rec_rule` identify)) exists_rule) (after flag) in
      let no flag = finish flag good (after flag) in
      DISJ_CASES_THEN2 yes no (SPEC `ok:bool` BOOL_CASES_AX)) start));;''',
             br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_IOTA_SELECTED;SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ok afterCheck.
   source_cachedFireCheck mode r fe d cv mI rP rl cvj cj us usj args margs st=INR(ok,afterCheck) /\
   (if ok then source_cachedBind(source_cachedRuleAt fe c cj c cj us)(\rhs.
     source_cachedPure(SOME(mkAppN rhs(APPEND(rule_take rP args)(rule_drop(rr_ctorParams rl)margs)))))afterCheck
    else source_cachedPure NONE afterCheck)=INR(value,next)`
    (X_CHOOSE_THEN `ok:bool`(X_CHOOSE_THEN `afterCheck:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterCheck /\
   source_fuelRuns(\fuel.source_fireCheck mode(source_pureKnot mode fuel)env d
    cv mI rP rl cvj us usj args margs)ok` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_FIRE_CHECK_SIMULATION;SOURCE_SELECTED_RULE_STORED];ALL_TAC] THEN
  ASM_CASES_TAC `ok:bool` THENL
   [SUBGOAL_THEN `?rhs.source_cachedRuleAt fe c cj c cj us afterCheck=INR(rhs,next) /\
     value=SOME(mkAppN rhs(APPEND(rule_take rP args)(rule_drop(rr_ctorParams rl)margs)))`
     (X_CHOOSE_THEN `rhs:kexpr` STRIP_ASSUME_TAC) THENL
     [ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
    SUBGOAL_THEN `source_cachedOK mode env next /\
     rhs=source_instantiateLevels(cv_lparams cv)us(rr_rhs rl)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CACHED_RULE_AT_CORRECT;injectivity "option";injectivity "constant_info"];ALL_TAC];
    RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN])] THEN
  UNDISCH_TAC `source_fuelRuns(\fuel.source_fireCheck mode(source_pureKnot mode fuel)env d
    cv mI rP rl cvj us usj args margs)ok` THEN REWRITE_TAC[SOURCE_FUEL_RUNS] THEN
  DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN
  EXISTS_TAC `fuel:num` THEN ASM_REWRITE_TAC[SOURCE_BIND_INR] THEN ASM_MESON_TAC[]);;'''),
            # SOURCE_CACHED_IOTA_PREPARED_SIMULATION
            (br'''  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth (CONJUNCTS inputs) in
    let args = CONJUNCT2(REWRITE_RULE[SOURCE_FRAME_MKAPPN]
      (SUBS [SYM(SPEC `major:kexpr` MKAPPN_GETAPP)] (f 8))) in
    let decline =
      REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE] THEN
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REWRITE_TAC[f 1] THEN NO_TAC in
    let split tm k =
      STRUCT_CASES_THEN (fun eq ->
        SUBST1_TAC eq THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
        (decline ORELSE (fun g -> k eq g)))
        (ISPEC tm (cases (fst(dest_type(type_of tm))))) in
    let selected found rule =
      source_refinement_cond_tac THEN ASM_REWRITE_TAC[] THEN
      (decline ORELSE DISCH_THEN(fun run ->
        ACCEPT_TAC(MATCH_MP SOURCE_CACHED_IOTA_SELECTED_SIMULATION
          (end_itlist CONJ [f 0;f 1;f 2;f 3;f 4;f 5;rule;found;f 6;f 7;args;run])))) in
    MP_TAC (f 9) THEN
    REWRITE_TAC[SOURCE_CACHED_IOTA_PREPARED;SOURCE_IOTA_PREPARED;f 2;LET_DEF;LET_END_DEF] THEN
    split `getAppFn major` (fun head ->
      let cj = hd(snd(strip_comb(rhs(concl head)))) in
      split (rhs(concl(SPEC cj (f 2)))) (fun hit ->
        split (rand(rhs(concl hit))) (fun ctor ->
          split (mk_comb(`source_findRecRule rules`,cj)) (selected (SUBS [ctor] hit)))))));;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_frame d)(getAppArgs major)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
  UNDISCH_TAC `source_cachedIotaPrepared mode r fe d c cv mI rP rules us args major st=INR(value,next)` THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_IOTA_PREPARED;SOURCE_IOTA_PREPARED;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn major`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE] THEN
  REPEAT(source_refinement_match_case_tac THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;
    SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE]) THEN
  REPEAT(source_refinement_cond_tac THEN ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE]) THEN
  DISCH_TAC THEN ASM_MESON_TAC[SOURCE_CACHED_IOTA_SELECTED_SIMULATION]);;'''),
        ],
    ),
    'Source_cached_iota_run': (
        '860da0708ee57036494062338716b05b9d774035092726d66b1027af19d6437d',
        [
            # SOURCE_CACHED_IOTA_NUM_ARGS_EXACT
            (br'''  MATCH_MP_TAC expr_INDUCT THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_IOTA_NUM_ARGS;getAppArgs;LENGTH;LENGTH_APPEND;ONE;ADD_CLAUSES]);;''',
             br'''  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_IOTA_NUM_ARGS;getAppArgs;LENGTH;LENGTH_APPEND;ADD_CLAUSES] THEN ARITH_TAC);;'''),
            # SOURCE_CACHED_IOTA_ACTIVE_SIMULATION
            (br'''  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth (CONJUNCTS inputs) in
    let args = CONJUNCT2(REWRITE_RULE[SOURCE_FRAME_MKAPPN]
      (SUBS [SYM(SPEC `e:kexpr` MKAPPN_GETAPP)] (f 7))) in
    let frame = call SOURCE_RECURSOR_MAJOR_FRAME [f 7;f 9] in
    X_CHOOSE_THEN `major:kexpr` (X_CHOOSE_THEN `interim:source_cached_state` (fun bind ->
      let prepare,run = CONJ_PAIR bind in
      let ready,rest = CONJ_PAIR(call SOURCE_CACHED_PREPARE_MAJOR_SIMULATION
        [f 0;f 1;f 2;f 3;frame;prepare]) in
      let major_ok,first = CONJ_PAIR rest in
      let good,second = CONJ_PAIR(call SOURCE_CACHED_IOTA_PREPARED_SIMULATION
        [f 0;ready;f 2;f 4;f 5;f 8;f 9;args;major_ok;run]) in
      REPEAT CONJ_TAC THENL
       [ACCEPT_TAC good;
        GEN_TAC THEN DISCH_THEN(fun some ->
          ACCEPT_TAC(CONJUNCT2(call SOURCE_CACHED_IOTA_PREPARED_OUTPUT_FRAME
            [f 0;ready;f 2;f 4;f 5;f 6;f 8;f 9;args;major_ok;SUBS [some] run])));
        MP_TAC(ISPECL [`\fuel.source_prepareMajor mode(source_pureKnot mode fuel)env d c rules(source_nth mI(getAppArgs e))`;
          `\fuel.source_iotaPrepared mode(source_pureKnot mode fuel)env d cv mI rP rules us(getAppArgs e)major`;
          `major:kexpr`;`value:kexpr option`]SOURCE_FUEL_RUNS_COMMON) THEN
        REWRITE_TAC[SOURCE_KNOT_IOTA_PARTS_MONOTONE;first;second] THEN
        REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN
        EXISTS_TAC `fuel:num` THEN ASM_REWRITE_TAC[SOURCE_BIND_INR]]))
      (REWRITE_RULE[SOURCE_CACHED_BIND_RUN] (f 10))));;''',
             br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?major interim.
   source_cachedPrepareMajor mode r fe d c rules(source_nth mI(getAppArgs e))st=INR(major,interim) /\
   source_cachedIotaPrepared mode r fe d c cv mI rP rules us(getAppArgs e)major interim=INR(value,next)`
   (X_CHOOSE_THEN `major:kexpr`(X_CHOOSE_THEN `interim:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_frame d)(getAppArgs e) /\ source_frame d(source_nth mI(getAppArgs e))`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_RECURSOR_MAJOR_FRAME;SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env interim /\ source_frame d major /\
   source_fuelRuns(\fuel.source_prepareMajor mode(source_pureKnot mode fuel)env d c rules
    (source_nth mI(getAppArgs e)))major` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_PREPARE_MAJOR_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ (!out.value=SOME out ==> source_frame d out) /\
   source_fuelRuns(\fuel.source_iotaPrepared mode(source_pureKnot mode fuel)env d
    cv mI rP rules us(getAppArgs e)major)value` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_IOTA_PREPARED_SIMULATION;SOURCE_CACHED_IOTA_PREPARED_OUTPUT_FRAME];ALL_TAC] THEN
  MP_TAC(ISPECL [`\fuel.source_prepareMajor mode(source_pureKnot mode fuel)env d c rules(source_nth mI(getAppArgs e))`;
   `\fuel.source_iotaPrepared mode(source_pureKnot mode fuel)env d cv mI rP rules us(getAppArgs e)major`;
   `major:kexpr`;`value:kexpr option`]SOURCE_FUEL_RUNS_COMMON) THEN
  ASM_REWRITE_TAC[SOURCE_KNOT_IOTA_PARTS_MONOTONE] THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN MESON_TAC[SOURCE_BIND_INR]);;'''),
            # SOURCE_CACHED_RUN_IOTA_SIMULATION
            (br'''  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth (CONJUNCTS inputs) in
    let decline =
      REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE] THEN
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
      REWRITE_TAC[f 1;distinctness "option"] THEN NO_TAC in
    let split tm k =
      STRUCT_CASES_THEN (fun eq ->
        SUBST1_TAC eq THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
        (decline ORELSE (fun g -> k eq g)))
        (ISPEC tm (cases (fst(dest_type(type_of tm))))) in
    let active found =
      source_refinement_cond_tac THEN POP_ASSUM(fun guard ->
        REWRITE_TAC[guard] THEN
        (decline ORELSE DISCH_THEN(fun run ->
          let result = MATCH_MP SOURCE_CACHED_IOTA_ACTIVE_SIMULATION
            (end_itlist CONJ [f 0;f 1;f 2;f 3;f 4;f 5;f 6;f 7;found;CONJUNCT1 guard;run]) in
          REWRITE_TAC[ETA_AX] THEN ACCEPT_TAC result))) in
    MP_TAC (f 8) THEN
    REWRITE_TAC[SOURCE_CACHED_RUN_IOTA;SOURCE_RUN_IOTA;SOURCE_IOTA_REC;f 2;LET_DEF;LET_END_DEF] THEN
    split `getAppFn e` (fun head ->
      let c = hd(snd(strip_comb(rhs(concl head)))) in
      split (rhs(concl(SPEC c (f 2)))) (fun hit ->
        split (rand(rhs(concl hit))) (fun ctor -> active (SUBS [ctor] hit))))));;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_cachedRunIota mode r fe d e st=INR(value,next)` THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_RUN_IOTA;SOURCE_RUN_IOTA;SOURCE_IOTA_REC;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn e`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE] THEN
  REPEAT(source_refinement_match_case_tac THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;
    SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE]) THEN
  REPEAT(source_refinement_cond_tac THEN ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE]) THEN
  DISCH_TAC THEN ASM_MESON_TAC[SOURCE_CACHED_IOTA_ACTIVE_SIMULATION;distinctness "option"]);;'''),
        ],
    ),
    'Source_beta_chained_normalization': (
        '217fe240e05fb3c88b91b4afd75b8c407d0ef1bc786fbeb6f87ec50abcee4f56',
        [
            # SOURCE_CORE_APPLICATION_JOIN
            (br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d f`;
    `\fuel.source_whnfCoreApp mode(source_pureKnot mode fuel)env cheap d head a`;
    `head:kexpr`;`value:kexpr`]SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_CORE_APP_FAMILY_MONOTONE] THEN
    MATCH_ACCEPT_TAC(REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
      (SPEC `SourceMemoCore cheap` SOURCE_KNOT_UNARY_FAMILY_MONOTONE));
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN EXISTS_TAC `SUC fuel` THEN
    ASM_REWRITE_TAC[SOURCE_KNOT_CORE_SLOT;SOURCE_WHNF_CORE_BODY;SOURCE_BIND_INR]]);;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d f`;
    `\fuel.source_whnfCoreApp mode(source_pureKnot mode fuel)env cheap d head a`;
    `head:kexpr`;`value:kexpr`]SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_CORE_APP_FAMILY_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `SUC fuel` THEN
    ASM_REWRITE_TAC[SOURCE_KNOT_CORE_SLOT;SOURCE_WHNF_CORE_BODY;SOURCE_BIND_INR]]);;'''),
            # SOURCE_CORE_SPINE_EXPANSION
            (br'''  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[mkAppN];
    REWRITE_TAC[mkAppN] THEN REPEAT GEN_TAC THEN POP_ASSUM(fun ih ->
      DISCH_TAC THEN MATCH_MP_TAC ih THEN MATCH_MP_TAC SOURCE_CORE_APPLICATION_EXPANSION THEN
      FIRST_ASSUM ACCEPT_TAC)]);;''',
             br'''  LIST_INDUCT_TAC THEN REWRITE_TAC[mkAppN] THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
   [ASM_REWRITE_TAC[];FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[SOURCE_CORE_APPLICATION_EXPANSION]]);;'''),
            # SOURCE_BETA_PEEL_ORIGINAL_CORE
            (br'''  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_BETA_PEEL_TERM;mkAppN];ALL_TAC] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `?ty body.term=ELam ty body` THENL
   [UNDISCH_TAC `?ty body.term=ELam ty body` THEN
    DISCH_THEN(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `body:kexpr` SUBST_ALL_TAC));
    STRUCT_CASES_THEN SUBST_ALL_TAC(ISPEC `term:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_BETA_PEEL_TERM] THEN ASM_MESON_TAC[]] THEN
  REWRITE_TAC[SOURCE_BETA_PEEL_TERM;SOURCE_INSTANTIATE_LIST_LAM;mkAppN] THEN
  POP_ASSUM(fun ih -> DISCH_THEN(fun run ->
    let rest = MATCH_MP ih run in
    let expand = SPECL [`t:kexpr list`;`mode:source_mode`;`env:kenv`;`cheap:bool`;`d:num`;
      `EApp (ELam (source_instantiateList acc ty 0) (source_instantiateList acc body (SUC 0))) h`;
      `source_instantiateList(CONS h acc)body 0`] SOURCE_CORE_SPINE_EXPANSION in
    MP_TAC expand THEN ANTS_TAC THENL
     [REWRITE_TAC[SOURCE_INSTANTIATE_LIST_CONS] THEN MATCH_ACCEPT_TAC SOURCE_CORE_BETA_EXPANSION;
      DISCH_THEN(fun step -> ACCEPT_TAC(MATCH_MP step rest))])));;''',
             br'''  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_BETA_PEEL_TERM;mkAppN];ALL_TAC] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `?ty body.term=ELam ty body` THENL
   [UNDISCH_TAC `?ty body.term=ELam ty body` THEN
    DISCH_THEN(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `body:kexpr` SUBST_ALL_TAC));
    STRUCT_CASES_TAC(ISPEC `term:kexpr`(cases "kexpr")) THEN
    ASM_REWRITE_TAC[SOURCE_BETA_PEEL_TERM] THEN ASM_MESON_TAC[]] THEN
  REWRITE_TAC[SOURCE_BETA_PEEL_TERM] THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_INSTANTIATE_LIST_LAM;mkAppN] THEN
  MATCH_MP_TAC SOURCE_CORE_SPINE_EXPANSION THEN
  EXISTS_TAC `source_instantiateList(CONS h acc)body 0` THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_INSTANTIATE_LIST_CONS] THEN
    MESON_TAC[SOURCE_CORE_BETA_EXPANSION;ONE];
    ASM_MESON_TAC[]]);;'''),
            # SOURCE_CACHED_BETA_ORIGINAL_CONTINUATION
            (br'''  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth (CONJUNCTS inputs) in
    let step,ready = CONJ_PAIR(MATCH_MP SOURCE_CACHED_BETA_PEEL_EXACT (CONJ (f 0) (f 1))) in
    let same = REWRITE_RULE[injectivity "source_cached_whnf_step"] step in
    let original = MATCH_MP SOURCE_BETA_PEEL_ORIGINAL_CORE (SUBS [same] (f 2)) in
    ACCEPT_TAC(CONJ ready original)));;''',
             br'''  MESON_TAC[SOURCE_CACHED_BETA_PEEL_EXACT;SOURCE_BETA_PEEL_ORIGINAL_CORE;
    injectivity "source_cached_whnf_step"]);;'''),
        ],
    ),
    'Source_cached_core_spine': (
        '343e8a0948d235f02d3a8a0e5a184279881ec75ce58dd9b8a381d957ec44b4f9',
        OPTION + [
            # SOURCE_CACHED_WHNF_APP_UNGUARDED
            (br'''  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(if source_cachedIotaArityOk fe(EApp v a) then source_cachedRunIota mode r fe d(EApp v a)
     else source_cachedPure NONE)=source_cachedRunIota mode r fe d(EApp v a)` MP_TAC THENL
   [ASM_CASES_TAC `source_cachedIotaArityOk fe(EApp v a)` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SOURCE_CACHED_IOTA_ARITY_DECLINE THEN
    FIRST_ASSUM ACCEPT_TAC;
    STRUCT_CASES_TAC(ISPEC `v:kexpr`(cases "kexpr")) THEN
    DISCH_THEN(fun guard -> REWRITE_TAC[SOURCE_CACHED_WHNF_APP;guard]) THEN MESON_TAC[]]);;''',
             br'''  REPEAT GEN_TAC THEN DISCH_TAC THEN STRUCT_CASES_TAC(ISPEC `v:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_WHNF_APP] THEN ASM_MESON_TAC[SOURCE_CACHED_IOTA_ARITY_DECLINE]);;'''),
            # SOURCE_CORE_IOTA_PREFIX_STUCK
            (br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CORE_APPLICATION_JOIN THEN EXISTS_TAC `v:kexpr` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `source_fuelRuns(\fuel.source_runIota mode(source_pureKnot mode fuel)env d(EApp v a))NONE` THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN EXISTS_TAC `fuel:num` THEN
  STRUCT_CASES_THEN SUBST_ALL_TAC(ISPEC `v:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_WHNF_CORE_APP;SOURCE_BIND_INR] THEN ASM_MESON_TAC[]);;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CORE_APPLICATION_JOIN THEN EXISTS_TAC `v:kexpr` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `source_fuelRuns(\fuel.source_runIota mode(source_pureKnot mode fuel)env d(EApp v a))NONE` THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN EXISTS_TAC `fuel:num` THEN
  STRUCT_CASES_TAC(ISPEC `v:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_WHNF_CORE_APP;SOURCE_BIND_INR] THEN ASM_MESON_TAC[]);;'''),
            # SOURCE_CORE_IOTA_PREFIX_EXPANSION
            (br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_CORE_APPLICATION_JOIN THEN EXISTS_TAC `v:kexpr` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\fuel.source_runIota mode(source_pureKnot mode fuel)env d(EApp v a)`;
    `\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d reduct`;
    `SOME(reduct:kexpr)`;`value:kexpr`]SOURCE_FUEL_RUNS_COMMON) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_RUN_IOTA_MONOTONE] THEN
    MATCH_ACCEPT_TAC(REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
      (SPEC `SourceMemoCore cheap` SOURCE_KNOT_UNARY_FAMILY_MONOTONE));
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN EXISTS_TAC `fuel:num` THEN
    STRUCT_CASES_THEN SUBST_ALL_TAC(ISPEC `v:kexpr`(cases "kexpr")) THEN
    ASM_REWRITE_TAC[SOURCE_WHNF_CORE_APP;SOURCE_BIND_INR] THEN ASM_MESON_TAC[]]);;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_CORE_APPLICATION_JOIN THEN EXISTS_TAC `v:kexpr` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\fuel.source_runIota mode(source_pureKnot mode fuel)env d(EApp v a)`;
    `\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d reduct`;
    `SOME(reduct:kexpr)`;`value:kexpr`]SOURCE_FUEL_RUNS_COMMON) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_RUN_IOTA_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN EXISTS_TAC `fuel:num` THEN
    STRUCT_CASES_TAC(ISPEC `v:kexpr`(cases "kexpr")) THEN
    ASM_REWRITE_TAC[SOURCE_WHNF_CORE_APP;SOURCE_BIND_INR] THEN ASM_MESON_TAC[]]);;'''),
            # SOURCE_BETA_PEEL_TERM_FRAME
            (br'''  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_BETA_PEEL_TERM;ALL];
    POP_ASSUM(fun ih ->
      REPEAT GEN_TAC THEN
      STRUCT_CASES_THEN SUBST_ALL_TAC(ISPEC `term:kexpr`(cases "kexpr")) THEN
      REWRITE_TAC[SOURCE_BETA_PEEL_TERM;SOURCE_FRAME_MKAPPN;
                  SOURCE_INSTANTIATE_LIST_LAM;SOURCE_FRAME_LAM;ALL] THEN
      STRIP_TAC THEN
      ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
       (MATCH_MP_TAC ih THEN REWRITE_TAC[SOURCE_INSTANTIATE_LIST_CONS] THEN
        CONJ_TAC THENL [MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN ASM_REWRITE_TAC[];
                        ASM_REWRITE_TAC[]])))]);;''',
             br'''  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_BETA_PEEL_TERM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `?ty body.term=ELam ty body` THENL
   [UNDISCH_TAC `?ty body.term=ELam ty body` THEN
    DISCH_THEN(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `body:kexpr` SUBST_ALL_TAC)) THEN
    ASM_REWRITE_TAC[SOURCE_BETA_PEEL_TERM] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_CONS] THEN
    ASM_MESON_TAC[SOURCE_INSTANTIATE_LIST_LAM;SOURCE_FRAME_LAM;SOURCE_FRAME_INSTANTIATE;ALL;ONE];
    STRUCT_CASES_TAC(ISPEC `term:kexpr`(cases "kexpr")) THEN
    ASM_REWRITE_TAC[SOURCE_BETA_PEEL_TERM;SOURCE_FRAME_MKAPPN] THEN ASM_MESON_TAC[]]);;'''),
            # SOURCE_CACHED_WHNF_APP_SIMULATION
            (br'''  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  let expand tail before after bridge =
    MP (SPECL [tail;`mode:source_mode`;`env:kenv`;`cheap:bool`;`d:num`;before;after]
      SOURCE_CORE_SPINE_EXPANSION) bridge in
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
      let f = List.nth (CONJUNCTS inputs) in
      let step,state = CONJ_PAIR(REWRITE_RULE[SOURCE_CACHED_WHNF_APP;SOURCE_CACHED_PURE_RUN] (f 10)) in
      REWRITE_TAC[step;state;mkAppN;SOURCE_CACHED_STEP_FRAME;SOURCE_ORIGINAL_CORE_STEP_RESULT;
                  f 1;f 7;f 9]);ALL_TAC] THEN
  REPEAT GEN_TAC THEN POP_ASSUM(fun ih -> DISCH_THEN(fun inputs ->
    let f = List.nth (CONJUNCTS inputs) in
    let arg,tail = CONJ_PAIR(REWRITE_RULE[ALL] (f 8)) in
    let lam eq =
      let step,ready = CONJ_PAIR(call SOURCE_CACHED_BETA_PEEL_EXACT
        [f 1;REWRITE_RULE[SOURCE_CACHED_WHNF_APP] (SUBS [eq] (f 10))]) in
      let body = CONJUNCT2(REWRITE_RULE[SOURCE_FRAME_LAM] (SUBS [eq] (f 7))) in
      let framed = MATCH_MP SOURCE_FRAME_INSTANTIATE
        (end_itlist CONJ (CONJUNCTS body @ [arg])) in
      let bridge = MP (SPECL [`mode:source_mode`;`env:kenv`;`cheap:bool`;`d:num`;`before:kexpr`;
        `ty:kexpr`;`body:kexpr`;`h:kexpr`] SOURCE_CORE_LAM_PREFIX_EXPANSION) (SUBS [eq] (f 9)) in
      let pass = expand `t:kexpr list` `EApp before h` `source_inst1 h 0 body` bridge in
      REWRITE_TAC[step;ready;mkAppN;SOURCE_CACHED_STEP_FRAME;SOURCE_ORIGINAL_CORE_STEP_RESULT] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SOURCE_BETA_PEEL_TERM_FRAME THEN
        REWRITE_TAC[SOURCE_INSTANTIATE_LIST_SINGLE;framed;tail];
        GEN_TAC THEN DISCH_THEN(fun run ->
          ACCEPT_TAC(MATCH_MP pass (REWRITE_RULE[SOURCE_INSTANTIATE_LIST_SINGLE]
            (MATCH_MP SOURCE_BETA_PEEL_ORIGINAL_CORE run))))] in
    let other not_lam =
      let unguarded = MP (SPECL [`h:kexpr`;`t:kexpr list`;`mode:source_mode`;`r:source_cached_calls`;
        `fe:source_indexed_env`;`d:num`;`v:kexpr`] SOURCE_CACHED_WHNF_APP_UNGUARDED) not_lam in
      let bind = REWRITE_RULE[unguarded;SOURCE_CACHED_BIND_RUN] (f 10) in
      let app = EQ_MP (SYM(SPECL [`d:num`;`v:kexpr`;`h:kexpr`] SOURCE_FRAME_APP)) (CONJ (f 7) arg) in
      X_CHOOSE_THEN `reduced:kexpr option` (X_CHOOSE_THEN `interim:source_cached_state` (fun parts ->
        let prep,run = CONJ_PAIR parts in
        let ready,rest = CONJ_PAIR(call SOURCE_CACHED_RUN_IOTA_SIMULATION
          [f 0;f 1;f 2;f 3;f 4;f 5;f 6;app;prep]) in
        let frame,fuel = CONJ_PAIR rest in
        let stuck eq =
          let origin = call SOURCE_CORE_IOTA_PREFIX_STUCK [not_lam;f 9;SUBS [eq] fuel] in
          let result = call ih [f 0;ready;f 2;f 3;f 4;f 5;f 6;app;tail;origin;REWRITE_RULE[eq] run] in
          REWRITE_TAC[mkAppN] THEN ACCEPT_TAC result in
        let fire eq =
          let step,state = CONJ_PAIR(REWRITE_RULE[eq;SOURCE_CACHED_PURE_RUN] run) in
          let bridge = call SOURCE_CORE_IOTA_PREFIX_EXPANSION [not_lam;f 9;SUBS [eq] fuel] in
          let pass = expand `t:kexpr list` `EApp before h` `reduct:kexpr` bridge in
          REWRITE_TAC[step;state;ready;mkAppN;SOURCE_CACHED_STEP_FRAME;SOURCE_ORIGINAL_CORE_STEP_RESULT;
                      SOURCE_FRAME_MKAPPN;MATCH_MP frame eq;tail] THEN ACCEPT_TAC pass in
        DISJ_CASES_THEN2 stuck (X_CHOOSE_THEN `reduct:kexpr` fire)
          (ISPEC `reduced:kexpr option`(cases "option")))) bind in
    DISJ_CASES_THEN2 (X_CHOOSE_THEN `ty:kexpr` (X_CHOOSE_THEN `body:kexpr` lam)) other
      (SPEC `?ty body.v=ELam ty body` EXCLUDED_MIDDLE))));;''',
             br'''  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CACHED_WHNF_APP;SOURCE_CACHED_PURE_RUN;SOURCE_CACHED_STEP_FRAME;
     SOURCE_ORIGINAL_CORE_STEP_RESULT;mkAppN] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `?ty body.v=ELam ty body` THENL
   [UNDISCH_TAC `?ty body.v=ELam ty body` THEN
    DISCH_THEN(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `body:kexpr` SUBST_ALL_TAC)) THEN
    SUBGOAL_THEN `step=SourceCachedWhnfContinue(source_betaPeelTerm t body[h]) /\ source_cachedOK mode env next`
     STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CACHED_WHNF_APP;SOURCE_CACHED_BETA_PEEL_EXACT];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_STEP_FRAME;SOURCE_ORIGINAL_CORE_STEP_RESULT;mkAppN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_BETA_PEEL_TERM_FRAME THEN REWRITE_TAC[SOURCE_INSTANTIATE_LIST_SINGLE] THEN
      ASM_MESON_TAC[SOURCE_FRAME_LAM;SOURCE_FRAME_INSTANTIATE;ALL];ALL_TAC] THEN
    X_GEN_TAC `out:kexpr` THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_CORE_SPINE_EXPANSION THEN EXISTS_TAC `source_inst1 h 0 body` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_CORE_LAM_PREFIX_EXPANSION];
      ASM_MESON_TAC[SOURCE_BETA_PEEL_ORIGINAL_CORE;SOURCE_INSTANTIATE_LIST_SINGLE]];ALL_TAC] THEN
  SUBGOAL_THEN `?reduced interim.source_cachedRunIota mode r fe d(EApp v h)st=INR(reduced,interim) /\
   (match reduced with SOME reduct->source_cachedPure(SourceCachedWhnfContinue(mkAppN reduct t))interim
    | NONE->source_cachedWhnfApp t mode r fe d(EApp v h)interim)=INR(step,next)`
   (X_CHOOSE_THEN `reduced:kexpr option`(X_CHOOSE_THEN `interim:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_WHNF_APP_UNGUARDED;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env interim /\ (!out.reduced=SOME out ==> source_frame d out) /\
   source_fuelRuns(\fuel.source_runIota mode(source_pureKnot mode fuel)env d(EApp v h))reduced`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_RUN_IOTA_SIMULATION;SOURCE_FRAME_APP;ALL];ALL_TAC] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `reduct:kexpr` ASSUME_TAC)
    (ISPEC `reduced:kexpr option`(cases "option")) THENL
   [SUBGOAL_THEN `source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d(EApp before h))(EApp v h)`
     ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CORE_IOTA_PREFIX_STUCK];ALL_TAC] THEN
    ASM_REWRITE_TAC[mkAppN] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[SOURCE_FRAME_APP;ALL];
    SUBGOAL_THEN `step=SourceCachedWhnfContinue(mkAppN reduct t) /\ next=interim` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_STEP_FRAME;SOURCE_ORIGINAL_CORE_STEP_RESULT;SOURCE_FRAME_MKAPPN;mkAppN] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[ALL];ALL_TAC] THEN X_GEN_TAC `out:kexpr` THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_CORE_SPINE_EXPANSION THEN EXISTS_TAC `reduct:kexpr` THEN
    ASM_MESON_TAC[SOURCE_CORE_IOTA_PREFIX_EXPANSION]]);;'''),
        ],
    ),
}
