"""Fabrication tactics that passed in the row 117 diagnostic."""

TACTICS = {
    'Source_cached_fabrication': (
        '75c598bd5ebee1da94e6f87c32de6a7e8e0211eb2222f31b8d18f2164d2bd1b6',
        [
            # SOURCE_KNOT_FABRICATION_WITNESSES
            (br'''  let io = `\fuel.source_call_inferio(source_pureKnot mode fuel)env d fab` and
      cmp = `\fuel.source_call_defeq(source_pureKnot mode fuel)env d tm tfab` and
      cert = `\fuel.if source_verifiedChecks mode then
        source_proofIrrel(source_pureKnot mode fuel)env d fab major else INR T` and
      pure = `\ok (fuel:num).if ok then (INR fab:source_error+kexpr) else INR major` and
      check = `\equal fuel.if equal then
        source_bind(if source_verifiedChecks mode then
          source_proofIrrel(source_pureKnot mode fuel)env d fab major else INR T)
          (\ok.if ok then INR fab else INR major) else INR major` and
      rest = `\tfab fuel.source_bind(source_call_defeq(source_pureKnot mode fuel)env d tm tfab)
        (\equal.if equal then source_bind(if source_verifiedChecks mode then
          source_proofIrrel(source_pureKnot mode fuel)env d fab major else INR T)
          (\ok.if ok then INR fab else INR major) else INR major)` in
  let bind p k facts th = REWRITE_RULE facts (BETA_RULE(ISPECL [p;k] th)) in
  let finish mono =
    let inner = bind cert pure [mono;FORALL_BOOL_THM;SOURCE_FUEL_MONOTONE_PURE] in
    let middle th = GEN `tfab:kexpr` (bind cmp check
      [SOURCE_KNOT_BINARY_FAMILY_MONOTONE;FORALL_BOOL_THM;
       inner SOURCE_FUEL_MONOTONE_BIND;SOURCE_FUEL_MONOTONE_PURE] th) in
    let outer = bind io rest [SOURCE_KNOT_PROOF_CALLS_MONOTONE;
      middle SOURCE_FUEL_MONOTONE_BIND] SOURCE_FUEL_RUNS_BIND in
    REWRITE_TAC[outer;middle SOURCE_FUEL_RUNS_BIND;RIGHT_EXISTS_AND_THM] THEN
    REWRITE_TAC[EXISTS_BOOL_THM;inner SOURCE_FUEL_RUNS_BIND;SOURCE_FUEL_RUNS_PURE] THEN
    AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN MESON_TAC[] in
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[SOURCE_CHECKED_FABRICATION] THEN
  SUBGOAL_THEN `source_fuelMonotone(\fuel.if source_verifiedChecks mode then
    source_proofIrrel(source_pureKnot mode fuel)env d fab major else INR T)`
    ASSUME_TAC THENL
   [ASM_CASES_TAC `source_verifiedChecks mode` THEN
    ASM_REWRITE_TAC[SOURCE_KNOT_PROOF_IRREL_MONOTONE;SOURCE_FUEL_MONOTONE_PURE];
    POP_ASSUM finish]);;''',
             br'''  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CHECKED_FABRICATION] THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_FUEL_MONOTONE_BIND;SOURCE_KNOT_PROOF_CALLS_MONOTONE;
    SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_KNOT_PROOF_IRREL_MONOTONE;SOURCE_FUEL_MONOTONE_PURE;
    SOURCE_FUEL_RUNS_PURE] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FUEL_RUNS_PURE]) THEN MESON_TAC[]);;'''),
            # SOURCE_CACHED_CHECKED_FABRICATION_SIMULATION
            (br'''  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  ASM_CASES_TAC `source_scopeAllowed d fab major` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[SOURCE_CACHED_CHECKED_FABRICATION;SOURCE_CACHED_PURE_RUN;
      SOURCE_CHECKED_FABRICATION;SOURCE_FUEL_RUNS_PURE] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`d:num`;`fab:kexpr`;`major:kexpr`] SOURCE_SCOPE_ALLOWED_FRAME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_CHECKED_FABRICATION;SOURCE_CACHED_BIND_RUN] THEN
  DISCH_THEN(X_CHOOSE_THEN `tfab:kexpr` (X_CHOOSE_THEN `afterInfer:source_cached_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `equal:bool`
      (X_CHOOSE_THEN `afterEq:source_cached_state` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))))) THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;
    `fab:kexpr`;`st:source_cached_state`;`tfab:kexpr`;`afterInfer:source_cached_state`]
    SOURCE_CACHED_IO_RUN_LOCAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;
    `tm:kexpr`;`tfab:kexpr`;`afterInfer:source_cached_state`;`equal:bool`;`afterEq:source_cached_state`]
    SOURCE_CACHED_DEFEQ_RUN_LOCAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`d:num`;`tm:kexpr`;`major:kexpr`;
    `fab:kexpr`;`value:kexpr`] SOURCE_KNOT_FABRICATION_WITNESSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISJ_CASES_THEN SUBST_ALL_TAC (SPEC `equal:bool` BOOL_CASES_AX) THENL
   [ALL_TAC;
    REWRITE_TAC[SOURCE_CACHED_PURE_RUN] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`tfab:kexpr`;`F`] THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  DISCH_THEN(X_CHOOSE_THEN `certified:bool` (X_CHOOSE_THEN `last:source_cached_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN SUBST1_TAC)))) THEN
  SUBGOAL_THEN `source_cachedOK mode env last /\
   source_fuelRuns(\fuel.if source_verifiedChecks mode then
     source_proofIrrel(source_pureKnot mode fuel)env d fab major else INR T)certified`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_cachedCertAt mode(source_cachedProofIrrel r d fab major)afterEq=
      INR(certified,last)` THEN
    ASM_CASES_TAC `source_verifiedChecks mode` THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_CERT_AT;SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE] THENL
     [DISCH_TAC THEN MATCH_MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
       `d:num`;`fab:kexpr`;`major:kexpr`;`afterEq:source_cached_state`;`certified:bool`;
       `last:source_cached_state`] SOURCE_CACHED_PROOF_IRREL_SIMULATION) THEN ASM_REWRITE_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`tfab:kexpr`;`T`] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `certified:bool` THEN ASM_REWRITE_TAC[]]);;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `source_scopeAllowed d fab major` THENL
   [ALL_TAC;
    RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_CHECKED_FABRICATION;SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[SOURCE_CHECKED_FABRICATION;SOURCE_FUEL_RUNS_PURE] THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `source_frame d fab` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_SCOPE_ALLOWED_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `?tfab afterInfer equal afterEq.
   source_cachedCallIO r d fab st=INR(tfab,afterInfer) /\
   source_cachedCallDefeq r d tm tfab afterInfer=INR(equal,afterEq) /\
   (if equal then source_cachedBind(source_cachedCertAt mode(source_cachedProofIrrel r d fab major))
      (\certified.source_cachedPure(if certified then fab else major))afterEq
    else source_cachedPure major afterEq)=INR(value,next)`
   (X_CHOOSE_THEN `tfab:kexpr`(X_CHOOSE_THEN `afterInfer:source_cached_state`
    (X_CHOOSE_THEN `equal:bool`(X_CHOOSE_THEN `afterEq:source_cached_state` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_CHECKED_FABRICATION;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterInfer /\ source_frame d tfab /\
   source_fuelRuns(\fuel.source_call_inferio(source_pureKnot mode fuel)env d fab)tfab`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_IO_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterEq /\
   source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env d tm tfab)equal`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
  ASM_CASES_TAC `equal:bool` THENL
   [SUBGOAL_THEN `?certified.source_cachedCertAt mode(source_cachedProofIrrel r d fab major)afterEq=
     INR(certified,next) /\ value=(if certified then fab else major)`
     (X_CHOOSE_THEN `certified:bool` STRIP_ASSUME_TAC) THENL
     [ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
    SUBGOAL_THEN `source_cachedOK mode env next /\
     source_fuelRuns(\fuel.if source_verifiedChecks mode then
      source_proofIrrel(source_pureKnot mode fuel)env d fab major else INR T)certified`
     STRIP_ASSUME_TAC THENL
     [ASM_CASES_TAC `source_verifiedChecks mode` THEN
      RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_CERT_AT;SOURCE_CACHED_PURE_RUN]) THEN
      ASM_REWRITE_TAC[SOURCE_FUEL_RUNS_PURE] THEN ASM_MESON_TAC[SOURCE_CACHED_PROOF_IRREL_SIMULATION];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_KNOT_FABRICATION_WITNESSES];
    RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
    ASM_MESON_TAC[SOURCE_KNOT_FABRICATION_WITNESSES]]);;'''),
        ],
    ),
}
