"""Iota certificate, input and fire proofs from the successful rows 120–122 diagnostic.

Each pair contains the replay tactic followed by the original tactic. The
separate wildcard pass applies the same spacing to source and observer.
"""

TACTICS = {
    'Source_cached_iota_certificates': (
        '04c2e8f42ecf5c798e20ce4ee0d6e38310c79b3bf455d037963fd052a201a62a',
        [
            # SOURCE_IOTA_CERTS_TRUE_JOIN
            (br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\fuel.source_call_infer(source_pureKnot mode fuel)env d arg`;
    `\fuel.source_call_defeq(source_pureKnot mode fuel)env d ta dom`;
    `\fuel.source_iotaCertsFull rest(source_pureKnot mode fuel)env d(source_inst1 arg 0 body)`;
    `ta:kexpr`;`T`;`value:bool`]SOURCE_FUEL_RUNS_THREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_KNOT_IOTA_CERTS_MONOTONE] THEN
    MATCH_ACCEPT_TAC(REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
      (SPEC `SourceMemoInfer` SOURCE_KNOT_UNARY_FAMILY_MONOTONE));
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_IOTA_CERTS_FULL;SOURCE_BIND_INR]]);;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\fuel.source_call_infer(source_pureKnot mode fuel)env d arg`;
    `\fuel.source_call_defeq(source_pureKnot mode fuel)env d ta dom`;
    `\fuel.source_iotaCertsFull rest(source_pureKnot mode fuel)env d(source_inst1 arg 0 body)`;
    `ta:kexpr`;`T`;`value:bool`]SOURCE_FUEL_RUNS_THREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_KNOT_IOTA_CERTS_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_IOTA_CERTS_FULL;SOURCE_BIND_INR]]);;'''),
            # SOURCE_IOTA_CERTS_FALSE_JOIN
            (br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\fuel.source_call_infer(source_pureKnot mode fuel)env d arg`;
    `\fuel.source_call_defeq(source_pureKnot mode fuel)env d ta dom`;`ta:kexpr`;`F`]SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE] THEN
    MATCH_ACCEPT_TAC(REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
      (SPEC `SourceMemoInfer` SOURCE_KNOT_UNARY_FAMILY_MONOTONE));
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_IOTA_CERTS_FULL;SOURCE_BIND_INR]]);;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\fuel.source_call_infer(source_pureKnot mode fuel)env d arg`;
    `\fuel.source_call_defeq(source_pureKnot mode fuel)env d ta dom`;`ta:kexpr`;`F`]SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_IOTA_CERTS_FULL;SOURCE_BIND_INR]]);;'''),
            # SOURCE_CACHED_IOTA_BINDER_SIMULATION
            (br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_IOTA_CERT_BINDER;SOURCE_CACHED_BIND_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[SOURCE_INSTANTIATE_LIST_PI;SOURCE_FRAME_PI_PARTS])
        (CONJUNCTS_THEN2 (LABEL_TAC "tail_run") MP_TAC))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `openedDom:kexpr` (X_CHOOSE_THEN `s1:source_cached_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `ta:kexpr` (X_CHOOSE_THEN `s2:source_cached_state`
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `ok:bool` (X_CHOOSE_THEN `s3:source_cached_state`
        (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))))))) THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`st:source_cached_state`;`dom:kexpr`;
    `acc:kexpr list`;`0`;`openedDom:kexpr`;`s1:source_cached_state`] SOURCE_CACHED_INST_LIST_EXACT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;
    `arg:kexpr`;`s1:source_cached_state`;`ta:kexpr`;`s2:source_cached_state`]
    SOURCE_CACHED_INFER_RUN_LOCAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;
    `ta:kexpr`;`source_instantiateList acc dom 0`;`s2:source_cached_state`;`ok:bool`;`s3:source_cached_state`]
    SOURCE_CACHED_DEFEQ_RUN_LOCAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISJ_CASES_THEN SUBST_ALL_TAC (SPEC `ok:bool` BOOL_CASES_AX) THEN
  REWRITE_TAC[SOURCE_INSTANTIATE_LIST_PI] THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`d:num`;`source_instantiateList acc body (SUC 0)`;`arg:kexpr`]
      SOURCE_FRAME_INSTANTIATE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "tail_run" (MP_TAC o SPECL [`body:kexpr`;`CONS (arg:kexpr) acc`;`s3:source_cached_state`;
      `value:bool`;`next:source_cached_state`]) THEN
    ASM_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_CONS] THEN
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`d:num`;`arg:kexpr`;`rest:kexpr list`;
      `source_instantiateList acc dom 0`;`source_instantiateList acc body (SUC 0)`;`ta:kexpr`;
      `value:bool`] SOURCE_IOTA_CERTS_TRUE_JOIN) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_CACHED_PURE_RUN] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`d:num`;`arg:kexpr`;`rest:kexpr list`;
      `source_instantiateList acc dom 0`;`source_instantiateList acc body (SUC 0)`;`ta:kexpr`]
      SOURCE_IOTA_CERTS_FALSE_JOIN) THEN ASM_REWRITE_TAC[]]);;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?openedDom ta ok s1 s2 s3.
    source_cachedInstList dom acc 0 st=INR(openedDom,s1) /\
    source_cachedCallInfer r d arg s1=INR(ta,s2) /\
    source_cachedCallDefeq r d ta openedDom s2=INR(ok,s3) /\
    (if ok then tail body(CONS arg acc)s3 else source_cachedPure F s3)=INR(value,next)`
    (X_CHOOSE_THEN `openedDom:kexpr`(X_CHOOSE_THEN `ta:kexpr`(X_CHOOSE_THEN `ok:bool`
     (X_CHOOSE_THEN `s1:source_cached_state`(X_CHOOSE_THEN `s2:source_cached_state`
      (X_CHOOSE_THEN `s3:source_cached_state` STRIP_ASSUME_TAC)))))) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_IOTA_CERT_BINDER;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `openedDom=source_instantiateList acc dom 0 /\ source_cachedOK mode env s1`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INST_LIST_EXACT];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d openedDom /\
    source_frame d(source_instantiateList(CONS arg acc)body 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INSTANTIATE_LIST_PI;SOURCE_FRAME_PI_PARTS;
      SOURCE_INSTANTIATE_LIST_CONS;SOURCE_FRAME_INSTANTIATE;ONE];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s2 /\ source_frame d ta /\
    source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d arg)ta`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s3 /\
    source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env d ta openedDom)ok`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
  ASM_CASES_TAC `ok:bool` THENL
   [SUBGOAL_THEN `source_cachedOK mode env next /\ source_fuelRuns
     (\fuel.source_iotaCertsFull rest(source_pureKnot mode fuel)env d
       (source_instantiateList(CONS arg acc)body 0))value` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_IOTA_CERTS_TRUE_JOIN;SOURCE_INSTANTIATE_LIST_PI;SOURCE_INSTANTIATE_LIST_CONS;ONE];
    RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
    ASM_MESON_TAC[SOURCE_IOTA_CERTS_FALSE_JOIN;SOURCE_INSTANTIATE_LIST_PI]]);;'''),
            # SOURCE_CACHED_IOTA_HEAD_SIMULATION
            (br'''  let binder = REWRITE_RULE[SOURCE_INSTANTIATE_LIST_NIL]
    (INST [`[]:kexpr list`,`acc:kexpr list`] (SPEC_ALL SOURCE_CACHED_IOTA_BINDER_SIMULATION)) in
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ty:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_CACHED_IOTA_CERT_HEAD;SOURCE_CACHED_PURE_RUN] THEN
  TRY(MATCH_ACCEPT_TAC binder) THEN
  REWRITE_TAC[SOURCE_IOTA_CERTS_FULL;SOURCE_FUEL_RUNS_PURE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;''',
             br'''  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ty:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_CACHED_IOTA_CERT_HEAD] THEN STRIP_TAC THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_IOTA_BINDER_SIMULATION;SOURCE_INSTANTIATE_LIST_NIL]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
  ASM_REWRITE_TAC[SOURCE_IOTA_CERTS_FULL;SOURCE_FUEL_RUNS_PURE] THEN ASM_MESON_TAC[]);;'''),
            # SOURCE_CACHED_IOTA_CERTS_SIMULATION
            (br'''  let params = [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`] in
  let tail = `\term vs.source_cachedIotaCerts t r d term vs` in
  let pure = STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_NIL;
    SOURCE_INSTANTIATE_LIST_FVAR;SOURCE_INSTANTIATE_LIST_APP;SOURCE_INSTANTIATE_LIST_LAM;
    SOURCE_INSTANTIATE_LIST_SORT;SOURCE_INSTANTIATE_LIST_CONST;SOURCE_INSTANTIATE_LIST_LET;
    SOURCE_INSTANTIATE_LIST_LIT;SOURCE_INSTANTIATE_LIST_PROJ;SOURCE_IOTA_CERTS_FULL;
    SOURCE_FUEL_RUNS_PURE] THEN NO_TAC in
  let facts = REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC in
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_IOTA_CERTS;SOURCE_CACHED_PURE_RUN] THEN pure;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL params) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (DISJ_CASES_THEN2 (X_CHOOSE_THEN `i:num` SUBST1_TAC) STRUCT_CASES_TAC
    (ISPEC `ty:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_CACHED_IOTA_CERTS;LET_DEF;LET_END_DEF;SOURCE_CACHED_PURE_RUN] THEN
  TRY pure) THENL
   [ASM_CASES_TAC `acc:kexpr list=[]` THENL
     [ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN] THEN pure;ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_BIND_RUN] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `opened:kexpr`
      (X_CHOOSE_THEN `interim:source_cached_state` (CONJUNCTS_THEN ASSUME_TAC)))) THEN
    MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`st:source_cached_state`;`EBVar i`;
      `acc:kexpr list`;`0`;`opened:kexpr`;`interim:source_cached_state`]
      SOURCE_CACHED_INST_LIST_EXACT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
    MATCH_MP_TAC (SPECL (params @ [`h:kexpr`;`t:kexpr list`;
      `source_instantiateList acc (EBVar i) 0`;tail;`interim:source_cached_state`;
      `value:bool`;`next:source_cached_state`]) SOURCE_CACHED_IOTA_HEAD_SIMULATION) THEN facts;
    STRIP_TAC THEN
    MATCH_MP_TAC (SPECL (params @ [`h:kexpr`;`t:kexpr list`])
      SOURCE_CACHED_IOTA_BINDER_SIMULATION) THEN
    EXISTS_TAC tail THEN EXISTS_TAC `st:source_cached_state` THEN facts]);;''',
             br'''  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CACHED_IOTA_CERTS;SOURCE_CACHED_PURE_RUN;SOURCE_IOTA_CERTS_FULL;
      SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!term vs before answer after.source_cachedOK mode env before /\
    source_frame d(source_instantiateList vs term 0) /\
    source_cachedIotaCerts t r d term vs before=INR(answer,after) ==>
    source_cachedOK mode env after /\ source_fuelRuns
     (\fuel.source_iotaCertsFull t(source_pureKnot mode fuel)env d(source_instantiateList vs term 0))answer`
    ASSUME_TAC THENL [ASM_MESON_TAC[ALL];ALL_TAC] THEN
  ASM_CASES_TAC `?i.ty=EBVar i` THENL
   [UNDISCH_TAC `?i.ty=EBVar i` THEN DISCH_THEN(X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THEN
    ASM_CASES_TAC `acc:kexpr list=[]` THENL
     [RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_IOTA_CERTS;LET_DEF;LET_END_DEF;SOURCE_CACHED_PURE_RUN]) THEN
      ASM_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_NIL;SOURCE_IOTA_CERTS_FULL;SOURCE_FUEL_RUNS_PURE] THEN ASM_MESON_TAC[];
      SUBGOAL_THEN `?opened interim.source_cachedInstList(EBVar i)acc 0 st=INR(opened,interim) /\
        source_cachedIotaCertHead(\term vs.source_cachedIotaCerts t r d term vs)r d h opened []interim=INR(value,next)`
        (X_CHOOSE_THEN `opened:kexpr`(X_CHOOSE_THEN `interim:source_cached_state` STRIP_ASSUME_TAC)) THENL
       [ASM_MESON_TAC[SOURCE_CACHED_IOTA_CERTS;LET_DEF;LET_END_DEF;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
      SUBGOAL_THEN `opened=source_instantiateList acc(EBVar i)0 /\ source_cachedOK mode env interim`
        STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INST_LIST_EXACT];ALL_TAC] THEN
      ASM_MESON_TAC[SOURCE_CACHED_IOTA_HEAD_SIMULATION;ALL]];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `ty:kexpr`(cases "kexpr")) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_IOTA_CERTS;LET_DEF;LET_END_DEF;SOURCE_CACHED_PURE_RUN]) THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_IOTA_BINDER_SIMULATION;ALL]) THEN
  ASM_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_FVAR;SOURCE_INSTANTIATE_LIST_APP;SOURCE_INSTANTIATE_LIST_LAM;
    SOURCE_INSTANTIATE_LIST_SORT;SOURCE_INSTANTIATE_LIST_CONST;SOURCE_INSTANTIATE_LIST_LET;
    SOURCE_INSTANTIATE_LIST_LIT;SOURCE_INSTANTIATE_LIST_PROJ;SOURCE_IOTA_CERTS_FULL;SOURCE_FUEL_RUNS_PURE] THEN
  ASM_MESON_TAC[]);;'''),
            # SOURCE_CACHED_IOTA_CERTS_FULL_SIMULATION
            (br'''  MATCH_ACCEPT_TAC(REWRITE_RULE[SOURCE_INSTANTIATE_LIST_NIL]
    (INST [`[]:kexpr list`,`acc:kexpr list`] (SPEC_ALL SOURCE_CACHED_IOTA_CERTS_SIMULATION))));;''',
             br'''  MESON_TAC[SOURCE_CACHED_IOTA_CERTS_SIMULATION;SOURCE_INSTANTIATE_LIST_NIL]);;'''),
        ],
    ),
    'Source_cached_iota_inputs': (
        '794fbcc64edf5164e0bf9bc7abbfd1b0be84e7e35690a3e746293616054b8028',
        [
            # SOURCE_BULK_PI_RESIDUAL_CHAINED
            (br'''  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_BULK_PI_RESIDUAL;SOURCE_PI_RESIDUAL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 (X_CHOOSE_THEN `i:num` SUBST1_TAC) STRUCT_CASES_TAC
    (ISPEC `term:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_BULK_PI_RESIDUAL;SOURCE_INSTANTIATE_LIST_FVAR;SOURCE_INSTANTIATE_LIST_APP;
    SOURCE_INSTANTIATE_LIST_LAM;SOURCE_INSTANTIATE_LIST_SORT;SOURCE_INSTANTIATE_LIST_CONST;
    SOURCE_INSTANTIATE_LIST_PI;SOURCE_INSTANTIATE_LIST_LET;SOURCE_INSTANTIATE_LIST_LIT;
    SOURCE_INSTANTIATE_LIST_PROJ;SOURCE_PI_RESIDUAL;SOURCE_INSTANTIATE_LIST_CONS] THEN
  ASM_CASES_TAC `acc:kexpr list=[]` THENL
   [ASM_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_NIL];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  STRUCT_CASES_TAC(ISPEC `source_instantiateList acc(EBVar i)0`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_BULK_RESIDUAL_HEAD;SOURCE_INSTANTIATE_LIST_SINGLE]);;''',
             br'''  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_BULK_PI_RESIDUAL;SOURCE_PI_RESIDUAL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `?i.term=EBVar i` THENL
   [UNDISCH_TAC `?i.term=EBVar i` THEN DISCH_THEN(X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THEN
    ASM_CASES_TAC `acc:kexpr list=[]` THENL
     [ASM_REWRITE_TAC[SOURCE_BULK_PI_RESIDUAL;SOURCE_PI_RESIDUAL;SOURCE_INSTANTIATE_LIST_NIL];
      ASM_REWRITE_TAC[SOURCE_BULK_PI_RESIDUAL] THEN
      STRUCT_CASES_TAC(ISPEC `source_instantiateList acc(EBVar i)0`(cases "kexpr")) THEN
      ASM_REWRITE_TAC[SOURCE_BULK_RESIDUAL_HEAD;SOURCE_PI_RESIDUAL] THEN
      ASM_MESON_TAC[SOURCE_INSTANTIATE_LIST_SINGLE]];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `term:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_BULK_PI_RESIDUAL;SOURCE_INSTANTIATE_LIST_FVAR;SOURCE_INSTANTIATE_LIST_APP;
    SOURCE_INSTANTIATE_LIST_LAM;SOURCE_INSTANTIATE_LIST_SORT;SOURCE_INSTANTIATE_LIST_CONST;
    SOURCE_INSTANTIATE_LIST_PI;SOURCE_INSTANTIATE_LIST_LET;SOURCE_INSTANTIATE_LIST_LIT;
    SOURCE_INSTANTIATE_LIST_PROJ;SOURCE_PI_RESIDUAL] THEN
  ASM_MESON_TAC[SOURCE_INSTANTIATE_LIST_CONS;ONE]);;'''),
            # SOURCE_BULK_PIN_SPINE_EXACT
            (br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BULK_PIN_SPINE] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `cursor=LENGTH(args:kexpr list)-1` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ADD_SUB];REWRITE_TAC[SOURCE_INST_SPINE_REVERSED_BULK]]);;''',
             br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BULK_PIN_SPINE] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `cursor=LENGTH(args:kexpr list)-1` SUBST1_TAC THENL
   [ASM_ARITH_TAC;REWRITE_TAC[SOURCE_INST_SPINE_REVERSED_BULK]]);;'''),
            # SOURCE_CACHED_PIN_ARGS_EXACT
            (br'''  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PIN_ARGS;SOURCE_BULK_PIN_SPINE_EXACT;MAP;SOURCE_CACHED_BIND;
    SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND]);;''',
             br'''  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_PIN_ARGS;SOURCE_BULK_PIN_SPINE_EXACT;MAP;SOURCE_CACHED_BIND;
    SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND]);;'''),
            # SOURCE_CACHED_IOTA_INDEX_SIMULATION
            (br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_IOTA_INDEX;SOURCE_IOTA_INDEX_OK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_CACHED_PI_RESIDUAL_EXACT;SOURCE_CACHED_BIND;SOURCE_CACHED_PURE;
      SOURCE_BIND_INR;FST;SND] THEN
    DISJ_CASES_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `res:kexpr` (fun th -> ASSUME_TAC th THEN SUBST1_TAC th))
      (ISPEC `source_piResidual margs ty` (cases "option")) THENL
     [REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_CACHED_PURE;injectivity "sum";PAIR_EQ;
        SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];
      REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
      SUBGOAL_THEN `source_frame d res` ASSUME_TAC THENL
       [MATCH_MP_TAC(SPECL [`margs:kexpr list`;`ty:kexpr`;`d:num`;`res:kexpr`]
          SOURCE_PI_RESIDUAL_FRAME) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
      SUBGOAL_THEN `ALL(source_frame d)(getAppArgs res)` ASSUME_TAC THENL
       [MP_TAC(SPECL [`getAppArgs res`;`d:num`;`getAppFn res`] SOURCE_FRAME_MKAPPN) THEN
        ASM_REWRITE_TAC[MKAPPN_GETAPP] THEN MESON_TAC[];ALL_TAC] THEN
      SUBGOAL_THEN `ALL(source_frame d)(rule_drop cnP(getAppArgs res))` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`cnP:num`;`source_frame d`;`getAppArgs res`] RULE_ALL_TAKE_DROP) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
      MATCH_MP_TAC(SPECL [`rule_drop cnP(getAppArgs res)`;`mode:source_mode`;`env:kenv`;
        `r:source_cached_calls`;`d:num`;`idx:kexpr list`;`st:source_cached_state`;`value:bool`;
        `next:source_cached_state`] SOURCE_CACHED_DEFEQ_LIST_SIMULATION) THEN ASM_REWRITE_TAC[]]]);;''',
             br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_IOTA_INDEX;SOURCE_CACHED_PI_RESIDUAL_EXACT;
    SOURCE_CACHED_BIND;SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND;SOURCE_IOTA_INDEX_OK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum";PAIR_EQ;SOURCE_FUEL_RUNS_PURE] THENL
   [MESON_TAC[];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `source_piResidual margs ty`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PURE;injectivity "sum";PAIR_EQ;SOURCE_FUEL_RUNS_PURE] THEN
  REPEAT STRIP_TAC THEN TRY(ASM_MESON_TAC[]) THEN
  ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_LIST_SIMULATION;SOURCE_PI_RESIDUAL_FRAME;
    SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP;RULE_ALL_TAKE_DROP]);;'''),
        ],
    ),
    'Source_cached_iota_fire': (
        'bf8e97d3dc2fdd02faeebe7703f9bbf8d365deffd17d63a81300f52373c522d0',
        [
            # SOURCE_CACHED_FIRE_TYPED_SIMULATION
            (br'''  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  let take x y next th = X_CHOOSE_THEN x (X_CHOOSE_THEN y next) th in
  let family run = rand(rator(concl run)) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth (CONJUNCTS inputs) in
    let actual = REWRITE_RULE[SOURCE_CACHED_FIRE_TYPED;SOURCE_CACHED_BIND_RUN] (f 7) in
    take `ty:kexpr` `afterType:source_cached_state` (fun typed ->
      let ok1,read = CONJ_PAIR(call SOURCE_CACHED_TYPE_AT_CORRECT
        [f 1;f 2;CONJUNCT1 typed]) in
      X_CHOOSE_THEN `ci:constant_info` (fun result ->
        let found,opened = CONJ_PAIR result in
        let same = REWRITE_RULE[injectivity "option"](TRANS (SYM found) (f 4)) in
        let ty = REWRITE_RULE[same;toConstantVal] opened in
        let frame = REWRITE_RULE[toConstantVal]
          (SPECL [`d:num`;`usj:klevel list`] (call SOURCE_STORED_TYPE_FRAME [f 3;f 4])) in
        take `certified:bool` `afterCerts:source_cached_state` (fun certs ->
          let run,branch = CONJ_PAIR(REWRITE_RULE[ty] certs) in
          let ok2,cert = CONJ_PAIR(call SOURCE_CACHED_IOTA_CERTS_FULL_SIMULATION
            [f 0;ok1;f 5;frame;run]) in
          let yes yes_th =
            let ok3,index = CONJ_PAIR(call SOURCE_CACHED_IOTA_INDEX_SIMULATION
              [f 0;ok2;frame;f 5;f 6;REWRITE_RULE[yes_th] branch]) in
            let both = ISPECL [family cert;family index;`T`;`value:bool`]
              SOURCE_FUEL_RUNS_COMMON in
            CONJ_TAC THENL [ACCEPT_TAC ok3;ALL_TAC] THEN
            MP_TAC both THEN ANTS_TAC THENL
             [REWRITE_TAC[SOURCE_KNOT_IOTA_CERTS_MONOTONE;SOURCE_KNOT_IOTA_INDEX_MONOTONE;
                REWRITE_RULE[yes_th] cert;index];
              DISCH_THEN(X_CHOOSE_THEN `fuel:num` (fun pair ->
                REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
                REWRITE_TAC[SOURCE_BIND_INR;BETA_RULE pair]))] in
          let no no_th =
            let stopped = REWRITE_RULE[no_th;SOURCE_CACHED_PURE_RUN] branch in
            X_CHOOSE_THEN `fuel:num` (fun one ->
              REWRITE_TAC[stopped;ok2;SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
              REWRITE_TAC[one;SOURCE_BIND_INR])
              (REWRITE_RULE[no_th;SOURCE_FUEL_RUNS] cert) in
          DISJ_CASES_THEN2 yes no (SPEC `certified:bool` BOOL_CASES_AX))
          (CONJUNCT2 typed)) read) actual));;''',
             br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_FIRE_TYPED;SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ty afterType certified afterCerts.
   source_cachedTypeAt fe cj cj usj st=INR(ty,afterType) /\
   source_cachedIotaCerts margs r d ty [] afterType=INR(certified,afterCerts) /\
   (if certified then source_cachedIotaIndex r d mI rP cnP ty margs idx afterCerts
    else source_cachedPure F afterCerts)=INR(value,next)`
   (X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `afterType:source_cached_state`
    (X_CHOOSE_THEN `certified:bool`(X_CHOOSE_THEN `afterCerts:source_cached_state` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterType /\
   ty=source_instantiateLevels(cv_lparams cvj)usj(cv_type cvj)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_TYPE_AT_CORRECT;injectivity "option";toConstantVal];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d ty` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STORED_TYPE_FRAME;toConstantVal];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterCerts /\
   source_fuelRuns(\fuel.source_iotaCertsFull margs(source_pureKnot mode fuel)env d ty)certified`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_IOTA_CERTS_FULL_SIMULATION];ALL_TAC] THEN
  ASM_CASES_TAC `certified:bool` THENL
   [SUBGOAL_THEN `source_cachedOK mode env next /\
     source_fuelRuns(\fuel.source_iotaIndexOk(source_pureKnot mode fuel)env d mI rP cnP ty margs idx)value`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_IOTA_INDEX_SIMULATION];ALL_TAC] THEN
    MP_TAC(ISPECL [`\fuel.source_iotaCertsFull margs(source_pureKnot mode fuel)env d ty`;
     `\fuel.source_iotaIndexOk(source_pureKnot mode fuel)env d mI rP cnP ty margs idx`;
     `T`;`value:bool`]SOURCE_FUEL_RUNS_COMMON) THEN
    ASM_REWRITE_TAC[SOURCE_KNOT_IOTA_CERTS_MONOTONE;SOURCE_KNOT_IOTA_INDEX_MONOTONE] THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN MESON_TAC[SOURCE_BIND_INR];
    RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_BIND_INR]]);;'''),
            # SOURCE_KNOT_FIRE_TYPED_MONOTONE
            (br'''  REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_KNOT_IOTA_CERTS_MONOTONE] THEN
  X_GEN_TAC `ok:bool` THEN BOOL_CASES_TAC `ok:bool` THEN
  REWRITE_TAC[SOURCE_KNOT_IOTA_INDEX_MONOTONE;SOURCE_FUEL_MONOTONE_PURE]);;''',
             br'''  REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_KNOT_IOTA_CERTS_MONOTONE] THEN GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[SOURCE_KNOT_IOTA_INDEX_MONOTONE;SOURCE_FUEL_MONOTONE_PURE]);;'''),
            # SOURCE_CACHED_FIRE_CHECK_SIMULATION
            (br'''  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  let take x y next th = X_CHOOSE_THEN x (X_CHOOSE_THEN y next) th in
  let family run = rand(rator(concl run)) in
  let split_run th = REWRITE_RULE[SOURCE_CACHED_BIND_RUN] th in
  let skip_pure th = REWRITE_RULE[SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND]
    (GEN_REWRITE_RULE LAND_CONV [SOURCE_CACHED_BIND] th) in
  let at_fuel fuel steps =
    EXISTS_TAC fuel THEN
    REWRITE_TAC([SOURCE_FIRE_CHECK;LET_DEF;LET_END_DEF;SOURCE_BIND_INR] @ steps) in
  let stop ok actual fuel steps =
    let stopped = REWRITE_RULE[SOURCE_CACHED_PURE_RUN] actual in
    REWRITE_TAC[stopped;ok;SOURCE_FUEL_RUNS] THEN at_fuel fuel steps in
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth (CONJUNCTS inputs) in
    let split n framed = SPEC n (MATCH_MP RULE_ALL_TAKE_DROP framed) in
    let left = CONJUNCT1(split `rr_ctorParams rl` (f 10)) in
    let indices = CONJUNCT2(split `rP:num` (CONJUNCT1(split `mI:num` (f 9)))) in
    let right = SPECL [`us:klevel list`;`cv_lparams cvj`]
      (call SOURCE_STORED_COMPARANDS_FRAME [f 4;f 5;f 6;f 8;f 9]) in
    let cmp = SPECL [`rl:rec_rule`;`cv_lparams cv`;`us:klevel list`;
      `cv_lparams cvj`;`args:kexpr list`;`rP:num`] SOURCE_CACHED_FIRE_COMPARANDS_EXACT in
    let test = `FST(source_recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rP)` in
    let same = MP (SPECL [`fe:source_indexed_env`;`env:kenv`;`rl:rec_rule`;
      `cvj:constant_val`;test] SOURCE_INDEXED_IOTA_CASE3_EQ) (f 2) in
    let start check = REWRITE_RULE[SOURCE_CACHED_FIRE_CHECK;SOURCE_CACHED_CERT_AT;
      check;cmp] (f 11) in
    let checked check =
      let head = REWRITE_RULE[same] (skip_pure(start check)) in
      let selected sel =
        take `levelResult:bool option` `afterLevels:source_cached_state` (fun levels ->
          let answer,ok1 = CONJ_PAIR(call SOURCE_CACHED_EQUIV_LIST_CORRECT
            [f 1;CONJUNCT1 levels]) in
          take `levelOk:bool` `afterLift:source_cached_state` (fun lifted ->
            let ok2,pure = CONJ_PAIR(CONJUNCT2(call SOURCE_CACHED_LIFT_FUELED_RUN
              [ok1;CONJUNCT1 lifted])) in
            let after flag = REWRITE_RULE[flag] (CONJUNCT2 lifted) in
            let prefix flag = [check;sel;REWRITE_RULE[answer;flag] pure] in
            let accepted flag =
              let selected_args = skip_pure(after flag) in
              take `paramsOk:bool` `afterParams:source_cached_state` (fun params ->
                let ok3,defeq = CONJ_PAIR(call SOURCE_CACHED_DEFEQ_LIST_SIMULATION
                  [f 0;ok2;left;right;CONJUNCT1 params]) in
                let tail b = REWRITE_RULE[b] (CONJUNCT2 params) in
                let yes b =
                  let ok4,typed = CONJ_PAIR(call SOURCE_CACHED_FIRE_TYPED_SIMULATION
                    [f 0;ok3;f 2;f 3;f 7;f 10;indices;tail b]) in
                  let both = ISPECL [family defeq;family typed;`T`;`value:bool`]
                    SOURCE_FUEL_RUNS_COMMON in
                  CONJ_TAC THENL [ACCEPT_TAC ok4;ALL_TAC] THEN
                  MP_TAC both THEN ANTS_TAC THENL
                   [REWRITE_TAC[SOURCE_KNOT_DEFEQ_LIST_MONOTONE;SOURCE_KNOT_FIRE_TYPED_MONOTONE;
                      REWRITE_RULE[b] defeq;typed];
                    DISCH_THEN(X_CHOOSE_THEN `fuel:num` (fun pair ->
                      REWRITE_TAC[SOURCE_FUEL_RUNS] THEN
                      at_fuel `fuel:num` (BETA_RULE pair::prefix flag)))] in
                let no b =
                  X_CHOOSE_THEN `fuel:num` (fun one ->
                    stop ok3 (tail b) `fuel:num` (one::prefix flag))
                    (REWRITE_RULE[b;SOURCE_FUEL_RUNS] defeq) in
                DISJ_CASES_THEN2 yes no (SPEC `paramsOk:bool` BOOL_CASES_AX))
                (split_run selected_args) in
            let rejected flag = stop ok2 (after flag) `0` (prefix flag) in
            DISJ_CASES_THEN2 accepted rejected (SPEC `levelOk:bool` BOOL_CASES_AX))
            (CONJUNCT2 levels)) (split_run(REWRITE_RULE[sel] head)) in
      let other sel = stop (f 1) (REWRITE_RULE[sel] head) `0` [check;sel] in
      DISJ_CASES_THEN2 selected other (SPEC (rhs(concl same)) BOOL_CASES_AX) in
    let trusted check = stop (f 1) (start check) `0` [check] in
    DISJ_CASES_THEN2 checked trusted (SPEC `source_verifiedChecks mode` BOOL_CASES_AX)));;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `cmp=source_recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rP` THEN
  SUBGOAL_THEN `ALL(source_frame d)(SND cmp) /\
    ALL(source_frame d)(rule_take(rr_ctorParams rl)margs) /\
    ALL(source_frame d)(rule_drop rP(rule_take mI args))` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "cmp" THEN ASM_MESON_TAC[SOURCE_STORED_COMPARANDS_FRAME;RULE_ALL_TAKE_DROP];ALL_TAC] THEN
  SUBGOAL_THEN `source_indexedIotaCase3 fe rl cvj(FST cmp)=source_iotaCase3 env rl cvj(FST cmp)`
   ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_IOTA_CASE3_EQ];ALL_TAC] THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_FIRE_CHECK;SOURCE_CACHED_CERT_AT;
   SOURCE_CACHED_FIRE_COMPARANDS_EXACT;GSYM(ASSUME `cmp=source_recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rP`);
   SOURCE_CACHED_BIND;SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND]) THEN
  ASM_CASES_TAC `source_verifiedChecks mode /\ source_iotaCase3 env rl cvj(FST cmp)` THENL
   [ALL_TAC;
    SUBGOAL_THEN `value=T /\ next=st` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CACHED_PURE_RUN;injectivity "sum";PAIR_EQ];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `0` THEN
    ASM_MESON_TAC[SOURCE_FIRE_CHECK_UNCONDITIONAL]] THEN
  SUBGOAL_THEN `?levelResult afterLevels levelOk afterLift.
   source_cachedEquivList usj(FST cmp)st=INR(levelResult,afterLevels) /\
   source_cachedLiftFueled SourceUniverseMismatch levelResult afterLevels=INR(levelOk,afterLift) /\
   (if levelOk then source_cachedBind(source_cachedDefeqList(rule_take(rr_ctorParams rl)margs)r d(SND cmp))
     (\paramsOk.if paramsOk then source_cachedFireTyped r fe d cj usj mI rP(rr_ctorParams rl)margs
       (rule_drop rP(rule_take mI args)) else source_cachedPure F)afterLift
    else source_cachedPure F afterLift)=INR(value,next)`
   (X_CHOOSE_THEN `levelResult:bool option`(X_CHOOSE_THEN `afterLevels:source_cached_state`
    (X_CHOOSE_THEN `levelOk:bool`(X_CHOOSE_THEN `afterLift:source_cached_state` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_BIND];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterLift /\ afterLift=afterLevels /\
   source_liftFueled SourceUniverseMismatch(uc_equivList usj(FST cmp))=INR levelOk`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_EQUIV_LIST_CORRECT;SOURCE_CACHED_LIFT_FUELED_RUN];ALL_TAC] THEN
  ASM_CASES_TAC `levelOk:bool` THENL
   [ALL_TAC;
    RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[SOURCE_FIRE_CHECK;LET_DEF;LET_END_DEF;GSYM(ASSUME `cmp=source_recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rP`);
     SOURCE_BIND_INR] THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `?paramsOk afterParams.
   source_cachedDefeqList(rule_take(rr_ctorParams rl)margs)r d(SND cmp)afterLift=INR(paramsOk,afterParams) /\
   (if paramsOk then source_cachedFireTyped r fe d cj usj mI rP(rr_ctorParams rl)margs
      (rule_drop rP(rule_take mI args))afterParams else source_cachedPure F afterParams)=INR(value,next)`
   (X_CHOOSE_THEN `paramsOk:bool`(X_CHOOSE_THEN `afterParams:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterParams /\
   source_fuelRuns(\fuel.source_defEqList(source_pureKnot mode fuel)env d
    (rule_take(rr_ctorParams rl)margs)(SND cmp))paramsOk` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_LIST_SIMULATION];ALL_TAC] THEN
  ASM_CASES_TAC `paramsOk:bool` THENL
   [SUBGOAL_THEN `source_cachedOK mode env next /\
     source_fuelRuns(\fuel.source_bind
      (source_iotaCertsFull margs(source_pureKnot mode fuel)env d
       (source_instantiateLevels(cv_lparams cvj)usj(cv_type cvj)))
      (\ok.if ok then source_iotaIndexOk(source_pureKnot mode fuel)env d mI rP(rr_ctorParams rl)
        (source_instantiateLevels(cv_lparams cvj)usj(cv_type cvj))margs(rule_drop rP(rule_take mI args))else INR F))value`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_FIRE_TYPED_SIMULATION];ALL_TAC] THEN
    MP_TAC(ISPECL [`\fuel.source_defEqList(source_pureKnot mode fuel)env d(rule_take(rr_ctorParams rl)margs)(SND cmp)`;
     `\fuel.source_bind(source_iotaCertsFull margs(source_pureKnot mode fuel)env d
        (source_instantiateLevels(cv_lparams cvj)usj(cv_type cvj)))
       (\ok.if ok then source_iotaIndexOk(source_pureKnot mode fuel)env d mI rP(rr_ctorParams rl)
         (source_instantiateLevels(cv_lparams cvj)usj(cv_type cvj))margs(rule_drop rP(rule_take mI args))else INR F)`;
     `T`;`value:bool`]SOURCE_FUEL_RUNS_COMMON) THEN
    ASM_REWRITE_TAC[SOURCE_KNOT_DEFEQ_LIST_MONOTONE;SOURCE_KNOT_FIRE_TYPED_MONOTONE] THEN
    DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_FIRE_CHECK;LET_DEF;LET_END_DEF;GSYM(ASSUME `cmp=source_recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rP`);
      SOURCE_BIND_INR];
    RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
    UNDISCH_TAC `source_fuelRuns(\fuel.source_defEqList(source_pureKnot mode fuel)env d(rule_take(rr_ctorParams rl)margs)(SND cmp))paramsOk` THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_FIRE_CHECK;LET_DEF;LET_END_DEF;GSYM(ASSUME `cmp=source_recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rP`);
      SOURCE_BIND_INR] THEN ASM_MESON_TAC[]]);;'''),
        ],
    ),
}
