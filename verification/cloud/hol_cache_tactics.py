"""Reversible proof tactic replacements before HOL wildcard separation."""

# Per source, pin the staged bytes and each (replacement, historical) pair.
TACTICS = {
    'Source_cached_instantiation_cache': (
        '1a97f0b6a95d6621c6495e6f9e5ce07391fb794e08ac11a983725092d3161557',
        [
            (br'''   [EXISTS_TAC `st:source_cached_state` THEN ASM_SIMP_TAC[SOURCE_INSTANTIATE_LIST_CUT];ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if is_comb(concl th) &&
    fst(dest_const(fst(strip_comb(concl th))))="source_cachedOK" then
      ASSUME_TAC(List.nth(CONJUNCTS(REWRITE_RULE[SOURCE_CACHED_OK] th)) 5)
    else failwith "cachedOK") THEN
  STRUCT_CASES_THEN (fun th -> ASSUME_TAC th THEN SUBST1_TAC th) (ISPEC `source_cachedInst st(e,vs,d)`(cases "option")) THENL''',
             br'''   [EXISTS_TAC `st:source_cached_state` THEN ASM_SIMP_TAC[SOURCE_INSTANTIATE_LIST_CUT];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `source_cachedInst st(e,vs,d)`(cases "option")) THENL'''),
            (br'''    ASM_MESON_TAC[PAIR_EQ];
    EXISTS_TAC `st:source_cached_state` THEN ASM_REWRITE_TAC[injectivity "sum";PAIR_EQ] THEN ASM_MESON_TAC[]]);;''',
             br'''    ASM_MESON_TAC[SOURCE_CACHED_OK;PAIR_EQ];
    EXISTS_TAC `st:source_cached_state` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CACHED_OK]]);;'''),
            (br'''    COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum";PAIR_EQ] THEN
    DISCH_THEN(fun th ->
      let finite,tail = CONJ_PAIR th in
      let bound,pair = CONJ_PAIR tail in
      ASSUME_TAC finite THEN ASSUME_TAC bound THEN SUBST1_TAC(SYM(CONJUNCT2 pair))) THEN
    ASM_SIMP_TAC[SOURCE_CACHED_SET_INST_FIELDS;SOURCE_INST_MEMO_INSERT_DOMAIN;
      SOURCE_INST_MEMO_EMPTY_DOMAIN;CARD_CLAUSES;FINITE_EMPTY;NOT_IN_EMPTY] THENL
     [COND_CASES_TAC THEN ASM_REWRITE_TAC[LE_SUC_LT];
      REWRITE_TAC[SOURCE_CACHED_INST_CAP;GSYM ONE;ARITH_RULE `1<=32000000`]];''',
             br'''    COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum";PAIR_EQ] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_SET_INST_FIELDS;SOURCE_INST_MEMO_INSERT_DOMAIN;
      SOURCE_INST_MEMO_EMPTY_DOMAIN;CARD_CLAUSES;FINITE_EMPTY;NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[CARD_CLAUSES] THEN
    ASM_MESON_TAC[ARITH_RULE `n<cap ==> SUC n<=cap`;ARITH_RULE `n<cap ==> n<=cap`;
      SOURCE_CACHED_INST_CAP;ARITH_RULE `1<=32000000`];'''),
        ]),
    'Source_cached_beta_peel': (
        'f10a18ae3cb6c375f5ec9226864877a5859d62f6f86fbd3fe86a5c483f8e4313',
        [
            (br'''    GEN_TAC THEN GEN_TAC THEN X_GEN_TAC `expr:kexpr` THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`st:source_cached_state`;`expr:kexpr`;`acc:kexpr list`;`0`]
      SOURCE_CACHED_INST_LIST_SUCCESS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `out:source_cached_state` STRIP_ASSUME_TAC) THEN
    STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC `expr:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_CACHED_BETA_PEEL;SOURCE_BETA_PEEL_TERM] THEN
    TRY(FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
    EXISTS_TAC `out:source_cached_state` THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_BIND;SOURCE_BIND_INR;FST;SND;SOURCE_CACHED_PURE]]);;''',
             br'''    REPEAT GEN_TAC THEN DISCH_TAC THEN STRUCT_CASES_TAC(ISPEC `t:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_CACHED_BETA_PEEL;SOURCE_BETA_PEEL_TERM] THEN
    TRY(ASM_MESON_TAC[]) THEN
    ASM_MESON_TAC[SOURCE_CACHED_INST_LIST_SUCCESS;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN]]);;'''),
            (br'''    X_GEN_TAC `expr:kexpr` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC `expr:kexpr`(cases "kexpr")) THEN''',
             br'''    REPEAT GEN_TAC THEN STRIP_TAC THEN STRUCT_CASES_TAC(ISPEC `t:kexpr`(cases "kexpr")) THEN'''),
        ]),
    'Source_cached_native_reduction': (
        '4e600ac57e7f96021e9e93ef98a02fc69ed382822b13983cb567d8a2a8b3afb6',
        [
            (br'''  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
  (fun (_,w as g) ->
    let lit = find_term (fun tm -> is_comb tm && is_const(rator tm) &&
      fst(dest_const(rator tm)) = "source_rawNatLit") w in
    STRUCT_CASES_TAC(ISPEC lit (cases "option"))g) THEN
  REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_CACHED_BIND_RUN;
    injectivity "option";distinctness "option";RIGHT_EXISTS_AND_THM;UNWIND_THM1] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  (fun (_,w as g) ->
    let lit = find_term (fun tm -> is_comb tm && is_const(rator tm) &&
      fst(dest_const(rator tm)) = "source_rawNatLit") w in
    STRUCT_CASES_TAC(ISPEC lit (cases "option"))g) THEN
  ASM_CASES_TAC `failOnLits:bool` THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_CACHED_THROW;distinctness "sum";
    injectivity "option";distinctness "option";UNWIND_THM1] THEN MESON_TAC[]);;''',
             br'''  EQ_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(fun th->try let tm=find_term(fun tm->let h,args=strip_comb tm in
      is_const h && fst(dest_const h)="_MATCH" && length args=2)(concl th) in
      STRUCT_CASES_TAC(ISPEC(hd(snd(strip_comb tm)))(cases "option"))
     with Failure _->failwith "expected first literal result") THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN]) THEN
    REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
    TRY(FIRST_X_ASSUM(fun th->try let tm=find_term(fun tm->let h,args=strip_comb tm in
      is_const h && fst(dest_const h)="_MATCH" && length args=2)(concl th) in
      STRUCT_CASES_TAC(ISPEC(hd(snd(strip_comb tm)))(cases "option"))
     with Failure _->failwith "expected second literal result")) THEN
    ASM_CASES_TAC `failOnLits:bool` THEN
    RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN;SOURCE_CACHED_THROW;distinctness "sum"]) THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `wa:kexpr`(X_CHOOSE_THEN `afterFirst:source_cached_state` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`wa:kexpr`;`afterFirst:source_cached_state`] THEN ASM_REWRITE_TAC[] THEN
    TRY(MAP_EVERY EXISTS_TAC [`wb:kexpr`;`next:source_cached_state`] THEN ASM_REWRITE_TAC[]) THEN
    ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN;SOURCE_CACHED_THROW;distinctness "sum"]]);;'''),
            (br'''    ASM_REWRITE_TAC[SOURCE_NAT_PAIR;SOURCE_BIND_INR] THEN MESON_TAC[];ALL_TAC] THEN''',
             br'''    ASM_REWRITE_TAC[SOURCE_NAT_PAIR;SOURCE_BIND_INR];ALL_TAC] THEN'''),
            (br'''   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_ACCEPT_TAC (REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
      (SPEC `SourceMemoWhnf` SOURCE_KNOT_UNARY_FAMILY_MONOTONE));
    DISCH_THEN(X_CHOOSE_THEN `fuel:num` (CONJUNCTS_THEN (ASSUME_TAC o BETA_RULE)))] THEN
  ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 STRIP_ASSUME_TAC(X_CHOOSE_THEN `n2:num` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_NAT_PAIR;SOURCE_BIND_INR] THEN MESON_TAC[]);;''',
             br'''   [ASM_REWRITE_TAC[] THEN MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    DISCH_THEN(X_CHOOSE_TAC `fuel:num`)] THEN
  ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 STRIP_ASSUME_TAC(X_CHOOSE_THEN `n2:num` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_NAT_PAIR;SOURCE_BIND_INR]);;'''),
            (br'''  UNDISCH_TAC `source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d a)middle` THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN
  STRUCT_CASES_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)(ISPEC `source_rawNatLit middle`(cases "option")) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN STRIP_ASSUME_TAC)) THEN
  (CONJ_TAC THENL [ASM_MESON_TAC[]; EXISTS_TAC `fuel:num` THEN ASM_REWRITE_TAC[SOURCE_BIND_INR]]));;''',
             br'''  STRUCT_CASES_TAC(ISPEC `source_rawNatLit middle`(cases "option")) THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d a)middle` THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN EXISTS_TAC `fuel:num` THEN
  ASM_REWRITE_TAC[SOURCE_BIND_INR]);;'''),
            (br'''  SUBGOAL_THEN
   `!r env d c failOnLits a b. source_natPair r env d c failOnLits a b=
     source_bind(source_call_whnf r env d a)(\wa.
      match source_rawNatLit wa with SOME n1->
       source_bind(source_call_whnf r env d b)(\wb.
        match source_rawNatLit wb with SOME n2->
         (if failOnLits then source_fail SourceUnsupported SourceNativeNatUnsupported
          else INR(source_natOpResult c n1 n2)) | NONE->INR NONE)
      | NONE->INR NONE)`
   ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_PAIR] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `wa:kexpr` THEN
    STRUCT_CASES_TAC(ISPEC `source_rawNatLit wa` (cases "option")) THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `wb:kexpr` THEN
    STRUCT_CASES_TAC(ISPEC `source_rawNatLit wb` (cases "option")) THEN REWRITE_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(fun pair ->
     let simulations = List.map(fun flag ->
       REWRITE_RULE[pair](GEN_ALL(INST[flag,`failOnLits:bool`]
         (SPEC_ALL SOURCE_CACHED_NAT_PAIR_SIMULATION)))) [`F`;`T`] in
       UNDISCH_TAC `source_cachedReduceNat r fe d e st=INR(value,next)` THEN
  UNDISCH_TAC `source_frame d e` THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_REDUCE_NAT;SOURCE_REDUCE_NAT] THEN
  REPEAT(FIRST[source_refinement_cond_tac;source_refinement_match_case_tac] THEN
    ASM_REWRITE_TAC[SOURCE_FRAME_APP;SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE]) THEN
  REPEAT STRIP_TAC THEN
  ASM_MESON_TAC(simulations @
    [SOURCE_CACHED_NATIVE_SUCC_SIMULATION;SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE;SOURCE_FRAME_APP])));;''',
             br'''  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_REDUCE_NAT]) THEN
  REWRITE_TAC[SOURCE_REDUCE_NAT] THEN
  REPEAT(FIRST[source_refinement_cond_tac;source_refinement_match_case_tac] THEN
    ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[])) THEN
  ASM_MESON_TAC(source_cached_nat_pair_simulation_cases @
    [SOURCE_CACHED_NATIVE_SUCC_SIMULATION;SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE;SOURCE_FRAME_APP]));;'''),
        ]),
}
