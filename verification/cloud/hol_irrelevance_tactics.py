"""Proof irrelevance tactics from the reviewed row 116 diagnostic."""

TACTICS = {
    'Source_cached_proof_irrelevance': (
        '29485e7f89872e89fae16ea7b44bd832d806b8aec3f55feeb00f58a062daab83',
        [
            # SOURCE_ORIGINAL_PROOF_IRREL_DECOMPOSE
            (br'''  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_ORIGINAL_PROOF_TYPE;SOURCE_ORIGINAL_BIND_ASSOC;
      SOURCE_PROOF_IRREL_RIGHT];
    REWRITE_TAC[SOURCE_ORIGINAL_PROOF_TYPE;SOURCE_ORIGINAL_BIND_ASSOC;
      SOURCE_PROOF_IRREL_SPLIT;ETA_AX]]);;''',
             br'''  REWRITE_TAC[SOURCE_ORIGINAL_PROOF_TYPE;SOURCE_ORIGINAL_BIND_ASSOC;
   SOURCE_PROOF_IRREL_RIGHT;SOURCE_PROOF_IRREL_SPLIT]);;'''),
            # SOURCE_KNOT_PROOF_TYPE_MONOTONE
            (br'''  let first = `\fuel.source_call_inferio(source_pureKnot mode fuel)env d e` and
      second = `\fuel.source_call_inferio(source_pureKnot mode fuel)env d ty` and
      finish = `\tty fuel.source_call_whnf(source_pureKnot mode fuel)env d tty` and
      rest = `\ty fuel.source_bind(source_call_inferio(source_pureKnot mode fuel)env d ty)
                (source_call_whnf(source_pureKnot mode fuel)env d)` in
  let inner th = REWRITE_RULE[ETA_AX;SOURCE_KNOT_PROOF_CALLS_MONOTONE]
    (BETA_RULE(ISPECL [second;finish] th)) in
  let mono = GEN `ty:kexpr` (inner SOURCE_FUEL_MONOTONE_BIND) in
  let outer th = REWRITE_RULE[SOURCE_KNOT_PROOF_CALLS_MONOTONE;mono]
    (BETA_RULE(ISPECL [first;rest] th)) in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ORIGINAL_PROOF_TYPE] THEN
  MATCH_ACCEPT_TAC(outer SOURCE_FUEL_MONOTONE_BIND));;''',
             br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ORIGINAL_PROOF_TYPE] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_KNOT_PROOF_CALLS_MONOTONE] THEN
  GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_KNOT_PROOF_CALLS_MONOTONE]);;'''),
            # SOURCE_KNOT_PROOF_TYPE_RUN
            (br'''  let first = `\fuel.source_call_inferio(source_pureKnot mode fuel)env d e` and
      second = `\fuel.source_call_inferio(source_pureKnot mode fuel)env d ty` and
      finish = `\tty fuel.source_call_whnf(source_pureKnot mode fuel)env d tty` and
      rest = `\ty fuel.source_bind(source_call_inferio(source_pureKnot mode fuel)env d ty)
                (source_call_whnf(source_pureKnot mode fuel)env d)` in
  let inner th = REWRITE_RULE[ETA_AX;SOURCE_KNOT_PROOF_CALLS_MONOTONE]
    (BETA_RULE(ISPECL [second;finish] th)) in
  let mono = GEN `ty:kexpr` (inner SOURCE_FUEL_MONOTONE_BIND) in
  let outer th = REWRITE_RULE[SOURCE_KNOT_PROOF_CALLS_MONOTONE;mono]
    (BETA_RULE(ISPECL [first;rest] th)) in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ORIGINAL_PROOF_TYPE;
    outer SOURCE_FUEL_RUNS_BIND;GEN `ty:kexpr` (inner SOURCE_FUEL_RUNS_BIND)] THEN
  MESON_TAC[]);;''',
             br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ORIGINAL_PROOF_TYPE] THEN
  SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_PROOF_CALLS_MONOTONE;SOURCE_FUEL_MONOTONE_BIND] THEN
  MESON_TAC[]);;'''),
            # SOURCE_CACHED_PROOF_TYPE_SIMULATION
            (br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_PROOF_TYPE;SOURCE_CACHED_BIND_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `ty:kexpr`
      (X_CHOOSE_THEN `first:source_cached_state` (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `tty:kexpr` (X_CHOOSE_THEN `second:source_cached_state`
          (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))))) THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;
    `e:kexpr`;`st:source_cached_state`;`ty:kexpr`;`first:source_cached_state`]
    SOURCE_CACHED_IO_RUN_LOCAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;
    `ty:kexpr`;`first:source_cached_state`;`tty:kexpr`;`second:source_cached_state`]
    SOURCE_CACHED_IO_RUN_LOCAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;
    `tty:kexpr`;`second:source_cached_state`;`value:kexpr`;`next:source_cached_state`]
    SOURCE_CACHED_WHNF_RUN_LOCAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_KNOT_PROOF_TYPE_RUN] THEN
  MAP_EVERY EXISTS_TAC [`ty:kexpr`;`tty:kexpr`] THEN ASM_REWRITE_TAC[]);;''',
             br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_PROOF_TYPE;SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ty first tty second.
   source_cachedCallIO r d e st=INR(ty,first) /\ source_cachedCallIO r d ty first=INR(tty,second) /\
   source_cachedCallWhnf r d tty second=INR(value,next)`
   (X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `first:source_cached_state`
    (X_CHOOSE_THEN `tty:kexpr`(X_CHOOSE_THEN `second:source_cached_state` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env first /\ source_frame d ty /\
   source_fuelRuns(\fuel.source_call_inferio(source_pureKnot mode fuel)env d e)ty` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_IO_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env second /\ source_frame d tty /\
   source_fuelRuns(\fuel.source_call_inferio(source_pureKnot mode fuel)env d ty)tty` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_IO_RUN_LOCAL];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_CACHED_WHNF_RUN_LOCAL;SOURCE_KNOT_PROOF_TYPE_RUN]);;'''),
            # SOURCE_CACHED_COMPARE_LEVEL_SIMULATION
            (br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_COMPARE_LEVEL;SOURCE_CACHED_BIND_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `answer:bool option`
    (X_CHOOSE_THEN `interim:source_cached_state` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`u:klevel`;`v:klevel`;
    `st:source_cached_state`;`answer:bool option`;`interim:source_cached_state`]
    SOURCE_CACHED_EQUIV_M_CORRECT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`SourceUniverseMismatch`;`uc_equiv u v`;
    `interim:source_cached_state`;`value:bool`;`next:source_cached_state`]
    SOURCE_CACHED_LIFT_FUELED_RUN) THEN ASM_REWRITE_TAC[] THEN ITAUT_TAC);;''',
             br'''  REWRITE_TAC[SOURCE_CACHED_COMPARE_LEVEL;SOURCE_CACHED_BIND_RUN] THEN
  MESON_TAC[SOURCE_CACHED_EQUIV_M_CORRECT;SOURCE_CACHED_LIFT_FUELED_RUN]);;'''),
            # SOURCE_KNOT_PROOF_IRREL_RIGHT_MONOTONE
            (br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ORIGINAL_PROOF_IRREL_DECOMPOSE] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\fuel.source_originalProofType(source_pureKnot mode fuel)env d b`;
     `\sb (fuel:num).match sb with ESort v->
       source_bind(source_liftFueled SourceUniverseMismatch(uc_equiv v LZero))
        (\right.INR(left /\ right)) | _->INR F`]
    SOURCE_FUEL_MONOTONE_BIND)) THEN
  REWRITE_TAC[SOURCE_KNOT_PROOF_TYPE_MONOTONE] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;''',
             br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ORIGINAL_PROOF_IRREL_DECOMPOSE] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_KNOT_PROOF_TYPE_MONOTONE] THEN
  GEN_TAC THEN REWRITE_TAC[SOURCE_FUEL_MONOTONE]);;'''),
            # SOURCE_CACHED_PROOF_IRREL_RIGHT_SIMULATION
            (br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_PROOF_IRREL_RIGHT;SOURCE_CACHED_BIND_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `sb:kexpr`
      (X_CHOOSE_THEN `interim:source_cached_state` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))))) THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;`b:kexpr`;
    `st:source_cached_state`;`sb:kexpr`;`interim:source_cached_state`]
    SOURCE_CACHED_PROOF_TYPE_SIMULATION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    (X_CHOOSE_TAC `fuel:num` o REWRITE_RULE[SOURCE_FUEL_RUNS]))) THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN
  SUBGOAL_THEN `source_proofIrrelRight(source_pureKnot mode fuel)env d b left =
    (match sb with ESort v->source_bind(source_liftFueled SourceUniverseMismatch(uc_equiv v LZero))
     (\right.INR(left /\ right)) | _->INR F)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT1 SOURCE_ORIGINAL_PROOF_IRREL_DECOMPOSE;SOURCE_BIND_INR];ALL_TAC] THEN
  STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC `sb:kexpr` (cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  TRY(STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `fuel:num` THEN
      ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `chosen:bool`
    (X_CHOOSE_THEN `afterRight:source_cached_state`
      (CONJUNCTS_THEN2 (fun run ->
        STRIP_ASSUME_TAC(MATCH_MP SOURCE_CACHED_COMPARE_LEVEL_SIMULATION
          (CONJ (ASSUME `source_cachedOK mode env interim`) run))) STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `fuel:num` THEN
  ASM_REWRITE_TAC[SOURCE_BIND_INR]);;''',
             br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_PROOF_IRREL_RIGHT;SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?sb interim.source_cachedProofType r d b st=INR(sb,interim) /\
   (match sb with ESort v->source_cachedBind(source_cachedCompareLevel v LZero)
    (\right.source_cachedPure(left /\ right))interim | _->source_cachedPure F interim)=INR(value,next)`
   (X_CHOOSE_THEN `sb:kexpr`(X_CHOOSE_THEN `interim:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env interim /\
   source_fuelRuns(\fuel.source_originalProofType(source_pureKnot mode fuel)env d b)sb`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_PROOF_TYPE_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   (match sb with ESort v->source_bind(source_liftFueled SourceUniverseMismatch(uc_equiv v LZero))
     (\right.INR(left /\ right)) | _->INR F)=INR value` STRIP_ASSUME_TAC THENL
   [STRUCT_CASES_TAC(ISPEC `sb:kexpr`(cases "kexpr")) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CACHED_COMPARE_LEVEL_SIMULATION;SOURCE_BIND_INR];ALL_TAC] THEN
  UNDISCH_TAC `source_fuelRuns(\fuel.source_originalProofType(source_pureKnot mode fuel)env d b)sb` THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN
  ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
  ASM_REWRITE_TAC[SOURCE_ORIGINAL_PROOF_IRREL_DECOMPOSE;SOURCE_BIND_INR]);;'''),
            # SOURCE_CACHED_PROOF_IRREL_SIMULATION
            (br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_PROOF_IRREL;SOURCE_CACHED_BIND_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `sa:kexpr`
      (X_CHOOSE_THEN `interim:source_cached_state` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))))) THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;`a:kexpr`;
    `st:source_cached_state`;`sa:kexpr`;`interim:source_cached_state`]
    SOURCE_CACHED_PROOF_TYPE_SIMULATION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC)) THEN
  ASM_CASES_TAC `?u.sa=ESort u` THENL
   [UNDISCH_TAC `?u.sa=ESort u` THEN DISCH_THEN(X_CHOOSE_THEN `u:klevel` SUBST_ALL_TAC);
    UNDISCH_TAC `source_fuelRuns(\fuel.source_originalProofType(source_pureKnot mode fuel)env d a)sa` THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN
    STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC `sa:kexpr` (cases "kexpr")) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[injectivity "kexpr";GSYM EXISTS_REFL;distinctness "kexpr"]) THEN
    REWRITE_TAC[SOURCE_CACHED_PURE_RUN] THEN
    TRY(FIRST_ASSUM CONTR_TAC) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[CONJUNCT2 SOURCE_ORIGINAL_PROOF_IRREL_DECOMPOSE;SOURCE_BIND_INR] THEN
    ASM_MESON_TAC[]] THEN
  REWRITE_TAC[SOURCE_CACHED_BIND_RUN] THEN
  DISCH_THEN(X_CHOOSE_THEN `left:bool` (X_CHOOSE_THEN `afterLevel:source_cached_state`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`u:klevel`;`LZero`;
    `interim:source_cached_state`;`left:bool`;`afterLevel:source_cached_state`]
    SOURCE_CACHED_COMPARE_LEVEL_SIMULATION) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;
    `b:kexpr`;`left:bool`;`afterLevel:source_cached_state`;`value:bool`;`next:source_cached_state`]
    SOURCE_CACHED_PROOF_IRREL_RIGHT_SIMULATION) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\fuel.source_originalProofType(source_pureKnot mode fuel)env d a`;
    `\fuel.source_proofIrrelRight(source_pureKnot mode fuel)env d b left`;`ESort u`;`value:bool`]
    SOURCE_FUEL_RUNS_COMMON) THEN
  ASM_REWRITE_TAC[SOURCE_KNOT_PROOF_TYPE_MONOTONE;SOURCE_KNOT_PROOF_IRREL_RIGHT_MONOTONE] THEN
  DISCH_THEN(X_CHOOSE_THEN `fuel:num` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
  ASM_REWRITE_TAC[CONJUNCT2 SOURCE_ORIGINAL_PROOF_IRREL_DECOMPOSE;SOURCE_BIND_INR]);;''',
             br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_PROOF_IRREL;SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?sa interim.source_cachedProofType r d a st=INR(sa,interim) /\
   (match sa with ESort u->source_cachedBind(source_cachedCompareLevel u LZero)
    (source_cachedProofIrrelRight r d b)interim | _->source_cachedPure F interim)=INR(value,next)`
   (X_CHOOSE_THEN `sa:kexpr`(X_CHOOSE_THEN `interim:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env interim /\
   source_fuelRuns(\fuel.source_originalProofType(source_pureKnot mode fuel)env d a)sa`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_PROOF_TYPE_SIMULATION];ALL_TAC] THEN
  ASM_CASES_TAC `?u.sa=ESort u` THENL
   [UNDISCH_TAC `?u.sa=ESort u` THEN DISCH_THEN(X_CHOOSE_THEN `u:klevel` SUBST_ALL_TAC);
    SUBGOAL_THEN `value=F /\ next=interim` STRIP_ASSUME_TAC THENL
     [STRUCT_CASES_TAC(ISPEC `sa:kexpr`(cases "kexpr")) THEN
      RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN ASM_MESON_TAC[];ALL_TAC] THEN
    UNDISCH_TAC `source_fuelRuns(\fuel.source_originalProofType(source_pureKnot mode fuel)env d a)sa` THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_PROOF_IRREL_DECOMPOSE;SOURCE_BIND_INR] THEN
    STRUCT_CASES_TAC(ISPEC `sa:kexpr`(cases "kexpr")) THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `?left afterLevel.source_cachedCompareLevel u LZero interim=INR(left,afterLevel) /\
   source_cachedProofIrrelRight r d b left afterLevel=INR(value,next)`
   (X_CHOOSE_THEN `left:bool`(X_CHOOSE_THEN `afterLevel:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterLevel /\
   source_liftFueled SourceUniverseMismatch(uc_equiv u LZero)=INR left` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_COMPARE_LEVEL_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_proofIrrelRight(source_pureKnot mode fuel)env d b left)value`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_PROOF_IRREL_RIGHT_SIMULATION];ALL_TAC] THEN
  MP_TAC(ISPECL [`\fuel.source_originalProofType(source_pureKnot mode fuel)env d a`;
   `\fuel.source_proofIrrelRight(source_pureKnot mode fuel)env d b left`;`ESort u`;`value:bool`]
   SOURCE_FUEL_RUNS_COMMON) THEN
  ASM_REWRITE_TAC[SOURCE_KNOT_PROOF_TYPE_MONOTONE;SOURCE_KNOT_PROOF_IRREL_RIGHT_MONOTONE] THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN
  MESON_TAC[SOURCE_ORIGINAL_PROOF_IRREL_DECOMPOSE;SOURCE_BIND_INR]);;'''),
        ],
    ),
}
