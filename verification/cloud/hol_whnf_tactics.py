"""Reversible proof tactic replacements before HOL wildcard separation."""

# Per source, pin the staged bytes and each (replacement, historical) pair.
TACTICS = {
    'Source_cached_whnf_loop': (
        '51d5d60239344b7938c4cfce6ec58bb6cb6f453442d3d3c1112f8582aeafa31d',
        [
            (br'''    `e1:kexpr`;`SOME (e2:kexpr)`;`value:kexpr`]SOURCE_FUEL_RUNS_THREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_WHNF_LOOP_MONOTONE;SOURCE_KNOT_NATIVE_MONOTONE] THEN
    MATCH_ACCEPT_TAC(REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
      (SPEC `SourceMemoCore F` SOURCE_KNOT_UNARY_FAMILY_MONOTONE));''',
             br'''    `e1:kexpr`;`SOME e2`;`value:kexpr`]SOURCE_FUEL_RUNS_THREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_WHNF_LOOP_MONOTONE;SOURCE_KNOT_NATIVE_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];'''),
            (br'''    `\fuel.source_whnfLoop(source_pureKnot mode fuel)env d n e2`;
    `e1:kexpr`;`NONE:kexpr option`;`value:kexpr`]SOURCE_FUEL_RUNS_THREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_WHNF_LOOP_MONOTONE;SOURCE_KNOT_NATIVE_MONOTONE] THEN
    MATCH_ACCEPT_TAC(REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
      (SPEC `SourceMemoCore F` SOURCE_KNOT_UNARY_FAMILY_MONOTONE));''',
             br'''    `\fuel.source_whnfLoop(source_pureKnot mode fuel)env d n e2`;
    `e1:kexpr`;`NONE:kexpr option`;`value:kexpr`]SOURCE_FUEL_RUNS_THREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_WHNF_LOOP_MONOTONE;SOURCE_KNOT_NATIVE_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];'''),
            (br'''    `\fuel.source_reduceNat(source_pureKnot mode fuel)env d e1`;`e1:kexpr`;`NONE:kexpr option`]SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_NATIVE_MONOTONE] THEN
    MATCH_ACCEPT_TAC(REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
      (SPEC `SourceMemoCore F` SOURCE_KNOT_UNARY_FAMILY_MONOTONE));''',
             br'''    `\fuel.source_reduceNat(source_pureKnot mode fuel)env d e1`;`e1:kexpr`;`NONE:kexpr option`]SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_NATIVE_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];'''),
            (br'''  DISCH_THEN(X_CHOOSE_THEN `e1:kexpr` (X_CHOOSE_THEN `s1:source_cached_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `native:kexpr option`
     (X_CHOOSE_THEN `s2:source_cached_state` (CONJUNCTS_THEN2 ASSUME_TAC (fun step ->
       MAP_EVERY EXISTS_TAC [`e1:kexpr`;`native:kexpr option`;`s1:source_cached_state`;`s2:source_cached_state`] THEN
       ASM_REWRITE_TAC[] THEN MP_TAC step))))))) THEN
  STRUCT_CASES_TAC(ISPEC `native:kexpr option` (cases "option")) THEN
  REWRITE_TAC[distinctness "option";injectivity "option";UNWIND_THM1;SOURCE_CACHED_BIND_RUN] THEN
  DISCH_THEN(X_CHOOSE_THEN `delta:kexpr option`
    (X_CHOOSE_THEN `s3:source_cached_state` (CONJUNCTS_THEN2 ASSUME_TAC (fun step ->
      MAP_EVERY EXISTS_TAC [`delta:kexpr option`;`s3:source_cached_state`] THEN
      ASM_REWRITE_TAC[] THEN MP_TAC step)))) THEN
  STRUCT_CASES_TAC(ISPEC `delta:kexpr option` (cases "option")) THEN
  REWRITE_TAC[distinctness "option";injectivity "option";UNWIND_THM1;SOURCE_CACHED_PURE_RUN]);;''',
             br'''  REPEAT STRIP_TAC THEN
  (fun (asl,w as g)->let th=find(fun th->can(find_term(fun tm->let h,args=strip_comb tm in
    is_const h && fst(dest_const h)="_MATCH" && length args=2))(concl th))(map snd asl) in
   let tm=find_term(fun tm->let h,args=strip_comb tm in
    is_const h && fst(dest_const h)="_MATCH" && length args=2)(concl th) in
   STRUCT_CASES_TAC(ISPEC(hd(snd(strip_comb tm)))(cases "option"))g) THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_BIND_RUN]) THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  TRY((fun (asl,w as g)->let th=find(fun th->can(find_term(fun tm->let h,args=strip_comb tm in
    is_const h && fst(dest_const h)="_MATCH" && length args=2))(concl th))(map snd asl) in
   let tm=find_term(fun tm->let h,args=strip_comb tm in
    is_const h && fst(dest_const h)="_MATCH" && length args=2)(concl th) in
   STRUCT_CASES_TAC(ISPEC(hd(snd(strip_comb tm)))(cases "option"))g)) THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN ASM_MESON_TAC[]);;'''),
            (br'''    STRIP_ASSUME_TAC THENL [MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`F`;`d:num`;`e:kexpr`;`st:source_cached_state`;`e1:kexpr`;`s1:source_cached_state`] SOURCE_CACHED_CORE_RUN_LOCAL) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s2 /\
    source_fuelRuns(\fuel.source_reduceNat(source_pureKnot mode fuel)env d e1)native`
    STRIP_ASSUME_TAC THENL [MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`fe:source_indexed_env`;`r:source_cached_calls`;`d:num`;`e1:kexpr`;`s1:source_cached_state`;`native:kexpr option`;`s2:source_cached_state`] SOURCE_CACHED_REDUCE_NAT_SIMULATION) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `e2:kexpr` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `delta:kexpr option`
     (X_CHOOSE_THEN `s3:source_cached_state`(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THENL
   [SUBGOAL_THEN `source_frame d e2` ASSUME_TAC THENL
     [MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`fe:source_indexed_env`;`r:source_cached_calls`;`d:num`;`e1:kexpr`;`s1:source_cached_state`;`e2:kexpr`;`s2:source_cached_state`] SOURCE_CACHED_NATIVE_OUTPUT_FRAME) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
    SUBST_ALL_TAC(ASSUME `native=SOME(e2:kexpr)`) THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`fe:source_indexed_env`;`r:source_cached_calls`;`d:num`;`e2:kexpr`;`s2:source_cached_state`;`value:kexpr`;`next:source_cached_state`] th)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC (SPECL [`mode:source_mode`;`env:kenv`;`d:num`;`n:num`;`e:kexpr`;`e1:kexpr`;`e2:kexpr`;`value:kexpr`] SOURCE_WHNF_FUELED_NATIVE_JOIN) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBST_ALL_TAC(ASSUME `native=(NONE:kexpr option)`) THEN
  SUBGOAL_THEN `source_cachedOK mode env s3 /\ source_unfoldDefinition env e1=delta` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`fe:source_indexed_env`;`e1:kexpr`;`s2:source_cached_state`;`delta:kexpr option`;`s3:source_cached_state`] SOURCE_CACHED_UNFOLD_RUN) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2(X_CHOOSE_THEN `e2:kexpr` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN `source_frame d e2` ASSUME_TAC THENL
     [MP_TAC(SPECL [`env:kenv`;`d:num`;`e1:kexpr`;`e2:kexpr`] SOURCE_DELTA_OUTPUT_FRAME) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
    SUBST_ALL_TAC(ASSUME `delta=SOME(e2:kexpr)`) THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`fe:source_indexed_env`;`r:source_cached_calls`;`d:num`;`e2:kexpr`;`s3:source_cached_state`;`value:kexpr`;`next:source_cached_state`] th)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC (SPECL [`mode:source_mode`;`env:kenv`;`d:num`;`n:num`;`e:kexpr`;`e1:kexpr`;`e2:kexpr`;`value:kexpr`] SOURCE_WHNF_FUELED_DELTA_JOIN) THEN ASM_REWRITE_TAC[];
    SUBST_ALL_TAC(ASSUME `delta=(NONE:kexpr option)`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (SPECL [`mode:source_mode`;`env:kenv`;`d:num`;`n:num`;`e:kexpr`;`e1:kexpr`] SOURCE_WHNF_FUELED_STUCK_JOIN) THEN ASM_REWRITE_TAC[]]);;''',
             br'''    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_CORE_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s2 /\
    source_fuelRuns(\fuel.source_reduceNat(source_pureKnot mode fuel)env d e1)native`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_REDUCE_NAT_SIMULATION];ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `e2:kexpr` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `delta:kexpr option`
     (X_CHOOSE_THEN `s3:source_cached_state`(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THENL
   [SUBGOAL_THEN `source_frame d e2` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CACHED_NATIVE_OUTPUT_FRAME];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_WHNF_FUELED_NATIVE_JOIN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s3 /\ source_unfoldDefinition env e1=delta` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_UNFOLD_RUN];ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2(X_CHOOSE_THEN `e2:kexpr` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN `source_frame d e2` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_DELTA_OUTPUT_FRAME];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_WHNF_FUELED_DELTA_JOIN];
    ASM_MESON_TAC[SOURCE_WHNF_FUELED_STUCK_JOIN]]);;'''),
        ]),
}
