"""Select a contiguous, source-only part of the frozen HOL knot plan.

The original descriptors give dependencies, not the missing compiler opens.
Additional opens below are visibility candidates justified by actual ML names
and recorded provider edges. Only a fresh compile and kernel replay can
establish that they suffice. This module never loads or runs HOL.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
PLAN = ROOT / 'verification/logs/hol-native-dynamic-knot-restoration-plan-v1.json'
PLAN_SHA256 = 'aee92daa2b854e9c0c8f1218bd8cf7ea224ab9422ffe10e081ee3a03b3cdcdf5'
PINS = {PLAN: PLAN_SHA256}

# Two arithmetic grouping repairs and proof repairs for cached execution and worker twins.
# Keep the archived hashes intact and check the inverse edit byte for byte.
# See HOL_KNOT_ARITHMETIC.md for the Lean clause and the counterexamples.
SOURCE_EDITS = {
    'Source_bulk_inference_frames': (
        '151640d6e0ecd862c07d5e97b94bf7a205519aab74e25423b1217f2caa90c10b',
        [
            (br'''    REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_ABSTRACT_RANGE_SUCCESSOR] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_ABSTRACT_WSCOPED THEN
    FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[ADD_CLAUSES])]);;''',
             br'''    REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_ABSTRACT_RANGE_SUCCESSOR] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_ABSTRACT_WSCOPED THEN
    ASM_REWRITE_TAC[ADD_CLAUSES]]);;''', 1),
            (br'''   source_leavesBounded(source_abstractRange d k 0 e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_ABSTRACT_RANGE_SCOPED THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL [`k:num`;`e:kexpr`;`d:num`;`0`] SOURCE_ABSTRACT_RANGE_BOUND) THEN
    ASM_REWRITE_TAC[LE_REFL;ADD_CLAUSES];
    MATCH_MP_TAC SOURCE_ABSTRACT_RANGE_LEAVES THEN FIRST_ASSUM ACCEPT_TAC]);;''',
             br'''   source_leavesBounded(source_abstractRange d k 0 e)`,
  REWRITE_TAC[SOURCE_FRAME] THEN MESON_TAC[SOURCE_ABSTRACT_RANGE_SCOPED;
   SOURCE_ABSTRACT_RANGE_BOUND;SOURCE_ABSTRACT_RANGE_LEAVES;ADD_CLAUSES;LE_REFL]);;''', 1),
        ]),
    'Source_cached_inference_loops': (
        '619856a9ccc9e0049ec0f05d80cff48eb6af078664d568d58ad55263678d14bc',
        [
            (br'''   source_cachedInferLamsOut stack d j cur st=INR(value,next) ==> next=st`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_INFER_LAMS_OUT;SOURCE_CACHED_PURE_RUN;
    SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_ABSTRACT_RANGE_RUN] THEN ASM_MESON_TAC[]);;''',
             br'''   source_cachedInferLamsOut stack d j cur st=INR(value,next) ==> next=st`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_INFER_LAMS_OUT;SOURCE_CACHED_PURE_RUN;
    SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_ABSTRACT_RANGE_RUN] THEN MESON_TAC[]);;''', 1),
        ]),
    'Source_cached_memo_wrappers': (
        '483371d2d0960ef690984ccf637686322d3e89b272db2f53dcb030b5673eb91e',
        [
            (br'''  REPEAT GEN_TAC THEN DISCH_THEN(fun fields ->
    let part = List.nth (CONJUNCTS fields) in
    let scoped th = CONJUNCT1(REWRITE_RULE[SOURCE_FRAME] th) in
    let finish ok fuel run =
      let frame = MATCH_MP SOURCE_CACHED_UNARY_FRAMES
        (end_itlist CONJ [part 0;part 2;part 3;part 5;run]) in
      REPEAT CONJ_TAC THENL [ACCEPT_TAC ok;ACCEPT_TAC frame;EXISTS_TAC fuel THEN ACCEPT_TAC run] in
    let hit facts =
      let found,same = CONJ_PAIR facts in
      let active = List.nth (CONJUNCTS(REWRITE_RULE[SOURCE_CACHED_OK] (part 4))) 3 in
      let backed = MATCH_MP SOURCE_CACHED_UNARY_HIT
        (end_itlist CONJ [active;found;scoped(part 5)]) in
      SUBST1_TAC same THEN X_CHOOSE_THEN `fuel:num` (finish (part 4) `fuel:num`) backed in
    let miss facts =
      X_CHOOSE_THEN `after:source_cached_state` (fun data ->
        let call,stored = CONJ_PAIR data in
        let ok,body = CONJ_PAIR (MATCH_MP (part 6) call) in
        let updated = MATCH_MP SOURCE_CACHED_STORE_UNARY_BODY
          (end_itlist CONJ [part 0;part 1;part 2;part 3;ok;part 5;body]) in
        SUBST1_TAC stored THEN X_CHOOSE_THEN `fuel:num` (fun run ->
          finish updated `SUC fuel` (REWRITE_RULE[GSYM SOURCE_CACHED_UNARY_KNOT_SUC] run)) body)
        (CONJUNCT2 facts) in
    DISJ_CASES_THEN2 hit miss (REWRITE_RULE[SOURCE_CACHED_MEMO_UNARY_RUN] (part 7))));;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(source_modeUnary lane(source_cachedActive st)e=SOME value /\ next=st) \/
    (source_modeUnary lane(source_cachedActive st)e=NONE /\
     ?after. body d e st=INR(value,after) /\
      next=source_cachedSetActive(source_modeStoreUnary lane e value(source_cachedActive after))after)`
   DISJ_CASES_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_MEMO_UNARY_RUN];
    ASM_MESON_TAC[SOURCE_CACHED_OK;SOURCE_FRAME;SOURCE_CACHED_UNARY_HIT;SOURCE_CACHED_UNARY_FRAMES];
    FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `after:source_cached_state` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `source_cachedOK mode env after /\
      ?fuel. source_cachedUnaryBody lane mode(source_pureKnot mode fuel)env d e=INR value`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `?fuel. source_cachedUnaryPure lane(source_pureKnot mode fuel)env d e=INR value`
      ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_UNARY_KNOT_SUC];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_CACHED_STORE_UNARY_BODY;SOURCE_CACHED_UNARY_FRAMES]]);;''', 1),
            (br'''  REPEAT GEN_TAC THEN DISCH_THEN(fun fields ->
    let part = List.nth (CONJUNCTS fields) in
    let scoped th = CONJUNCT1(REWRITE_RULE[SOURCE_FRAME] th) in
    let finish ok fuel run =
      CONJ_TAC THENL [ACCEPT_TAC ok;EXISTS_TAC fuel THEN ACCEPT_TAC run] in
    let hit facts =
      let found,same = CONJ_PAIR facts in
      let active = List.nth (CONJUNCTS(REWRITE_RULE[SOURCE_CACHED_OK] (part 4))) 3 in
      let backed = MATCH_MP SOURCE_CACHED_BINARY_HIT
        (end_itlist CONJ [active;found;scoped(part 5);scoped(part 6)]) in
      SUBST1_TAC same THEN X_CHOOSE_THEN `fuel:num` (finish (part 4) `fuel:num`) backed in
    let miss facts =
      X_CHOOSE_THEN `after:source_cached_state` (fun data ->
        let call,stored = CONJ_PAIR data in
        let ok,body = CONJ_PAIR (MATCH_MP (part 7) call) in
        let updated = MATCH_MP SOURCE_CACHED_STORE_BINARY_BODY
          (end_itlist CONJ [part 0;part 1;part 2;part 3;ok;part 5;part 6;body]) in
        SUBST1_TAC stored THEN X_CHOOSE_THEN `fuel:num` (fun run ->
          finish updated `SUC fuel` (REWRITE_RULE[GSYM SOURCE_KNOT_DEFEQ_SLOT] run)) body)
        (CONJUNCT2 facts) in
    DISJ_CASES_THEN2 hit miss (REWRITE_RULE[SOURCE_CACHED_MEMO_BINARY_RUN] (part 8))));;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(source_modeBinary(source_cachedActive st)(a,b)=SOME value /\ next=st) \/
    (source_modeBinary(source_cachedActive st)(a,b)=NONE /\
     ?after. body d a b st=INR(value,after) /\
      next=source_cachedSetActive(source_modeStoreBinary a b value(source_cachedActive after))after)`
   DISJ_CASES_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_MEMO_BINARY_RUN];
    ASM_MESON_TAC[SOURCE_CACHED_OK;SOURCE_FRAME;SOURCE_CACHED_BINARY_HIT];
    FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `after:source_cached_state` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `source_cachedOK mode env after /\
      ?fuel. source_defeqBody mode(source_pureKnot mode fuel)env d a b=INR value`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_CACHED_STORE_BINARY_BODY;SOURCE_KNOT_DEFEQ_SLOT]]);;''', 1),
            (br'''  STRUCT_CASES_TAC(ISPEC `source_modeUnary lane(source_cachedActive st)e`(cases "option")) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;injectivity "sum";injectivity "option";
    distinctness "option";PAIR_EQ;EXISTS_PAIR_THM;FST;SND] THEN
  (fun (_,w as g) -> if not (is_exists(lhand w)) then MESON_TAC[] g else
   (EQ_TAC THENL
     [DISCH_THEN(CHOOSE_THEN(X_CHOOSE_THEN `after:source_cached_state` (fun facts ->
        let call,both = CONJ_PAIR facts in
        let same,written = CONJ_PAIR both in
        EXISTS_TAC `after:source_cached_state` THEN
        ACCEPT_TAC(SUBS [same] (CONJ call (SYM written))))));
      DISCH_THEN(X_CHOOSE_THEN `after:source_cached_state` (fun facts ->
        let call,written = CONJ_PAIR facts in
        EXISTS_TAC `value:kexpr` THEN EXISTS_TAC `after:source_cached_state` THEN
        ACCEPT_TAC(CONJ call (CONJ (REFL `value:kexpr`) (SYM written)))))])g));;''',
             br'''  STRUCT_CASES_TAC(ISPEC `source_modeUnary lane(source_cachedActive st)e`(cases "option")) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;injectivity "sum";injectivity "option";
    distinctness "option";PAIR_EQ] THEN MESON_TAC[PAIR;FST;SND]);;''', 1),
            (br'''  STRUCT_CASES_TAC(ISPEC `source_modeBinary(source_cachedActive st)(a,b)`(cases "option")) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;injectivity "sum";injectivity "option";
    distinctness "option";PAIR_EQ;EXISTS_PAIR_THM;FST;SND] THEN
  (fun (_,w as g) -> if not (is_exists(lhand w)) then MESON_TAC[] g else
   (EQ_TAC THENL
     [DISCH_THEN(CHOOSE_THEN(X_CHOOSE_THEN `after:source_cached_state` (fun facts ->
        let call,both = CONJ_PAIR facts in
        let same,written = CONJ_PAIR both in
        EXISTS_TAC `after:source_cached_state` THEN
        ACCEPT_TAC(SUBS [same] (CONJ call (SYM written))))));
      DISCH_THEN(X_CHOOSE_THEN `after:source_cached_state` (fun facts ->
        let call,written = CONJ_PAIR facts in
        EXISTS_TAC `value:bool` THEN EXISTS_TAC `after:source_cached_state` THEN
        ACCEPT_TAC(CONJ call (CONJ (REFL `value:bool`) (SYM written)))))])g));;''',
             br'''  STRUCT_CASES_TAC(ISPEC `source_modeBinary(source_cachedActive st)(a,b)`(cases "option")) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;injectivity "sum";injectivity "option";
    distinctness "option";PAIR_EQ] THEN MESON_TAC[PAIR;FST;SND]);;''', 1),
        ]),
    'Source_fuel_run_composition': (
        '9cf95066bdc42cac1871aa7fc949392c377c2a597dd0de7f4668b1c5571c88de',
        [
            (br'''let SOURCE_FUEL_MONOTONE_PURE = prove
 (`!value:A. source_fuelMonotone(\fuel:num. INR value:source_error+A)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN MESON_TAC[]);;''',
             br'''let SOURCE_FUEL_MONOTONE_PURE = prove
 (`!value:A. source_fuelMonotone(\fuel:num. INR value:source_error+A)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE]);;''', 1),
        ]),
    'Source_indexed_class_readers': (
        'bd9c125bc9cf6a3f0483d2d005e79ef8bf8c7178b79d00fc967e7454097659f3',
        [
            (br'''  REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o REWRITE_RULE[ETA_AX] o REWRITE_RULE[GSYM FUN_EQ_THM]) THEN''',
             br'''  REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o REWRITE_RULE[GSYM FUN_EQ_THM]) THEN''', 2),
            (br'''    find_const;LENGTH;EL;HD;TL;FST;SND;caps_nparams;ONE;LT_0] THEN CONV_TAC NUM_REDUCE_CONV);;''',
             br'''    find_const;LENGTH;EL;HD;TL;FST;SND;caps_nparams] THEN CONV_TAC NUM_REDUCE_CONV);;''', 1),
        ]),
    'Source_indexed_lookup_v2': (
        '8937e39897f28a38a8e1a0dbe9208f5706ca20dde3fd6aae8a4595e455803570',
        [
            (br'''  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_INDEX_READ;SOURCE_INDEX_BUILD;find_const] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `LENGTH(t:constant_info list)<bound` ASSUME_TAC THENL
     [UNDISCH_TAC `LENGTH(CONS h t:constant_info list)<=bound` THEN REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SOURCE_INDEX_READ]) THEN''',
             br'''  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_INDEX_BUILD;find_const] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[SOURCE_INDEX_READ] THEN SUBGOAL_THEN `LENGTH(t:constant_info list)<bound` ASSUME_TAC THENL
     [UNDISCH_TAC `LENGTH(CONS h t:constant_info list)<=bound` THEN REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN''', 1),
            (br'''  REPEAT GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[find_const;distinctness "option"]) THEN''',
             br'''  REPEAT GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"]) THEN''', 1),
            (br'''  ASM_REWRITE_TAC[SOURCE_DROP] THEN
  ASM_CASES_TAC `ci_name h=n` THENL
   [ASM_REWRITE_TAC[SOURCE_INDEX_READ;SOURCE_INDEX_BUILD] THEN
    MATCH_MP_TAC EQ_SYM THEN MATCH_MP_TAC SOURCE_INDEX_DROP_ABSENT THEN
    MATCH_MP_TAC SOURCE_INDEX_NAME_ABSENT THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[SOURCE_INDEX_READ;SOURCE_INDEX_BUILD] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SOURCE_INDEX_READ]) THEN ASM_REWRITE_TAC[]]);;''',
             br'''  ASM_REWRITE_TAC[SOURCE_INDEX_BUILD;SOURCE_DROP] THEN
  ASM_CASES_TAC `ci_name h=n` THENL
   [ASM_REWRITE_TAC[SOURCE_INDEX_READ] THEN
    MATCH_MP_TAC EQ_SYM THEN MATCH_MP_TAC SOURCE_INDEX_DROP_ABSENT THEN
    MATCH_MP_TAC SOURCE_INDEX_NAME_ABSENT THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;''', 1),
            (br'''  ASM_CASES_TAC `source_tableStruct h=n` THEN ASM_REWRITE_TAC[SOURCE_FIND] THEN''',
             br'''  ASM_CASES_TAC `source_tableStruct h=n` THEN ASM_REWRITE_TAC[] THEN''', 1),
            (br'''  DISCH_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC SOURCE_INDEX_FILTER_TABLE THEN
  FIRST_ASSUM ACCEPT_TAC);;''',
             br'''  MESON_TAC[SOURCE_INDEX_FILTER_TABLE]);;''', 1),
            (br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`before:source_full_env`;`after:source_full_env`;
                `new:constant_info list`;`newTables:source_proj_table list`]
               SOURCE_SPLIT_PREFIX_EXACT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_RESTRICT_FIND;SOURCE_INDEXED_RESTRICT_TABLE]);;''',
             br'''  MESON_TAC[SOURCE_SPLIT_PREFIX_EXACT;SOURCE_INDEXED_RESTRICT_FIND;SOURCE_INDEXED_RESTRICT_TABLE]);;''', 1),
        ]),
    'Source_split_view': (
        '1f962998671c383cdb9511a1850ca3dea621d6a5bb4ef0b4300b411f9cac6504',
        [
            (br'''   [MATCH_MP_TAC SOURCE_SPLIT_FILTER_TRUE THEN
    REWRITE_TAC[GSYM SOURCE_FULL_FIND] THEN
    UNDISCH_TAC `source_fullTablesWF before` THEN REWRITE_TAC[SOURCE_FULL_TABLES_WF] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2);ALL_TAC] THEN''',
             br'''   [MATCH_MP_TAC SOURCE_SPLIT_FILTER_TRUE THEN ASM_MESON_TAC[SOURCE_FULL_TABLES_WF;SOURCE_FULL_FIND];ALL_TAC] THEN''', 1),
        ]),
    'Source_cached_inference_simulation': (
        'e8d5c41d688033be814bdce186355c116903036f61c3ad43e550fd4089b346d8',
        [
            (br'''  let unpack x s =
    DISCH_THEN(X_CHOOSE_THEN x(X_CHOOSE_THEN s(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) in
  let supply x s =
    MAP_EVERY EXISTS_TAC [x;s] THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] in
  let finish = REWRITE_TAC[SOURCE_CACHED_REQUIRE;SOURCE_CACHED_INST_ONE;
    SOURCE_CACHED_BIND;SOURCE_CACHED_PURE;SOURCE_CACHED_THROW;
    SOURCE_BIND_INR;SOURCE_BIND_INL;distinctness "sum"] in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_BODY] THEN
  REPLICATE_TAC 4 (PURE_ONCE_REWRITE_TAC[SOURCE_CACHED_BIND_RUN] THEN BETA_TAC) THEN
  EQ_TAC THENL
   [unpack `tty:kexpr` `s1:source_cached_state` THEN
    unpack `u:klevel` `s2:source_cached_state` THEN
    unpack `tv:kexpr` `s3:source_cached_state` THEN
    DISCH_THEN(X_CHOOSE_THEN `ok:bool`(X_CHOOSE_THEN `s4:source_cached_state` MP_TAC)) THEN
    BOOL_CASES_TAC `ok:bool` THEN finish THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`tty:kexpr`;`u:klevel`;`tv:kexpr`;`s1:source_cached_state`;
      `s2:source_cached_state`;`s3:source_cached_state`;`s4:source_cached_state`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(itlist X_CHOOSE_THEN [`tty:kexpr`;`u:klevel`;`tv:kexpr`;`s1:source_cached_state`;
      `s2:source_cached_state`;`s3:source_cached_state`;`s4:source_cached_state`] STRIP_ASSUME_TAC) THEN
    supply `tty:kexpr` `s1:source_cached_state` THEN
    supply `u:klevel` `s2:source_cached_state` THEN
    supply `tv:kexpr` `s3:source_cached_state` THEN
    supply `T` `s4:source_cached_state` THEN finish THEN FIRST_ASSUM ACCEPT_TAC]);;''',
             br'''  REWRITE_TAC[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_REQUIRE_RUN;
   SOURCE_CACHED_INST_ONE;SOURCE_CACHED_PURE_RUN] THEN MESON_TAC[]);;''', 1),
            (br'''  let apply_run th args =
    MP_TAC(SPECL ([`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`] @ args) th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_LET_BODY_TRACE;SOURCE_FRAME_LET_PARTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "calls")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (itlist X_CHOOSE_THEN [`tty:kexpr`;`u:klevel`;`tv:kexpr`;`s1:source_cached_state`;
        `s2:source_cached_state`;`s3:source_cached_state`;`s4:source_cached_state`] STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_frame d(source_inst1 v 0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  apply_run SOURCE_CACHED_INFER_RUN_LOCAL
    [`ty:kexpr`;`st:source_cached_state`;`tty:kexpr`;`s1:source_cached_state`] THEN
  apply_run SOURCE_CACHED_SORT_RUN_LOCAL
    [`tty:kexpr`;`s1:source_cached_state`;`u:klevel`;`s2:source_cached_state`] THEN
  apply_run SOURCE_CACHED_INFER_RUN_LOCAL
    [`v:kexpr`;`s2:source_cached_state`;`tv:kexpr`;`s3:source_cached_state`] THEN
  USE_THEN "calls" (MP_TAC o SPECL [`d:num`;`tv:kexpr`;`ty:kexpr`] o
    CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[SOURCE_CACHED_CALLS_SIM]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CACHED_RESULT_SIM] THEN
  DISCH_THEN(MP_TAC o SPECL [`s3:source_cached_state`;`T`;`s4:source_cached_state`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  apply_run SOURCE_CACHED_INFER_RUN_LOCAL
    [`source_inst1 v 0 body`;`s4:source_cached_state`;`value:kexpr`;`next:source_cached_state`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\fuel.source_call_infer(source_pureKnot mode fuel)env d ty`;
    `\fuel.source_ensureSort(source_pureKnot mode fuel)env d tty`;
    `\fuel.source_call_infer(source_pureKnot mode fuel)env d v`;
    `\fuel.source_call_defeq(source_pureKnot mode fuel)env d tv ty`;
    `\fuel.source_call_infer(source_pureKnot mode fuel)env d(source_inst1 v 0 body)`;
    `tty:kexpr`;`u:klevel`;`tv:kexpr`;`T`;`value:kexpr`] SOURCE_FUEL_RUNS_FIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
      (SPEC `SourceMemoInfer` SOURCE_KNOT_UNARY_FAMILY_MONOTONE);
      SOURCE_KNOT_SORT_FAMILY_MONOTONE;SOURCE_KNOT_BINARY_FAMILY_MONOTONE];
    DISCH_THEN(X_CHOOSE_THEN `fuel:num` (STRIP_ASSUME_TAC o REWRITE_RULE[])) THEN
    EXISTS_TAC `fuel:num` THEN''',
             br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_LET_BODY_TRACE;SOURCE_FRAME_LET_PARTS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d(source_inst1 v 0 body)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_INSTANTIATE];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s1 /\ source_frame d tty /\
    source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d ty)tty`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s2 /\
    source_fuelRuns(\fuel.source_ensureSort(source_pureKnot mode fuel)env d tty)u`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_SORT_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s3 /\ source_frame d tv /\
    source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d v)tv`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s4 /\
    source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env d tv ty)T`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_CALLS_SIM;SOURCE_CACHED_RESULT_SIM];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
    source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d(source_inst1 v 0 body))value`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\fuel.source_call_infer(source_pureKnot mode fuel)env d ty`;
    `\fuel.source_ensureSort(source_pureKnot mode fuel)env d tty`;
    `\fuel.source_call_infer(source_pureKnot mode fuel)env d v`;
    `\fuel.source_call_defeq(source_pureKnot mode fuel)env d tv ty`;
    `\fuel.source_call_infer(source_pureKnot mode fuel)env d(source_inst1 v 0 body)`;
    `tty:kexpr`;`u:klevel`;`tv:kexpr`;`T`;`value:kexpr`]SOURCE_FUEL_RUNS_FIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE;
      SOURCE_KNOT_SORT_FAMILY_MONOTONE;SOURCE_KNOT_BINARY_FAMILY_MONOTONE];
    DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `fuel:num` THEN''', 1),
            (br'''  let apply_run th args =
    MP_TAC(SPECL args th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_BIND_RUN;SOURCE_FRAME_PROJ] THEN
  REPLICATE_TAC 4 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `tpe:kexpr` (X_CHOOSE_THEN `s1:source_cached_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `te:kexpr`
      (X_CHOOSE_THEN `s2:source_cached_state` STRIP_ASSUME_TAC))))) THEN
  apply_run SOURCE_CACHED_GRADE_INFER_RUN
    [`full:bool`;`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;
     `pe:kexpr`;`st:source_cached_state`;`tpe:kexpr`;`s1:source_cached_state`] THEN
  apply_run SOURCE_CACHED_GRADE_WHNF_RUN
    [`full:bool`;`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;
     `tpe:kexpr`;`s1:source_cached_state`;`te:kexpr`;`s2:source_cached_state`] THEN
  apply_run SOURCE_CACHED_PROJECTION_CORRECT
    [`mode:source_mode`;`env:kenv`;`fe:source_indexed_env`;`sn:kname`;`i:num`;
     `pe:kexpr`;`te:kexpr`;`s2:source_cached_state`;`value:kexpr`;`next:source_cached_state`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL [`\fuel.source_call_infer(source_gradeCalls full mode fuel)env d pe`;
    `\fuel.source_call_whnf(source_gradeCalls full mode fuel)env d tpe`;`tpe:kexpr`;`te:kexpr`]
    SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_GRADE_INFER_FUEL_MONOTONE;SOURCE_GRADE_WHNF_FUEL_MONOTONE];
    DISCH_THEN(X_CHOOSE_THEN `fuel:num` (STRIP_ASSUME_TAC o REWRITE_RULE[])) THEN
    EXISTS_TAC `fuel:num` THEN ASM_REWRITE_TAC[SOURCE_INFER_BODY;SOURCE_BIND_INR]]);;''',
             br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_BIND_RUN;SOURCE_FRAME_PROJ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?tpe te s1 s2.
    source_cachedCallInfer r d pe st=INR(tpe,s1) /\
    source_cachedCallWhnf r d tpe s1=INR(te,s2) /\
    source_cachedInferProjection fe sn i pe te s2=INR(value,next)`
    (X_CHOOSE_THEN `tpe:kexpr`(X_CHOOSE_THEN `te:kexpr`
     (X_CHOOSE_THEN `s1:source_cached_state`(X_CHOOSE_THEN `s2:source_cached_state` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s1 /\ source_frame d tpe /\
    source_fuelRuns(\fuel.source_call_infer(source_gradeCalls full mode fuel)env d pe)tpe`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_GRADE_INFER_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s2 /\
    source_fuelRuns(\fuel.source_call_whnf(source_gradeCalls full mode fuel)env d tpe)te`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_GRADE_WHNF_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ source_inferProjection env sn i pe te=INR value`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_PROJECTION_CORRECT];ALL_TAC] THEN
  MP_TAC(ISPECL [`\fuel.source_call_infer(source_gradeCalls full mode fuel)env d pe`;
    `\fuel.source_call_whnf(source_gradeCalls full mode fuel)env d tpe`;`tpe:kexpr`;`te:kexpr`]
    SOURCE_FUEL_RUNS_COMMON) THEN
  ASM_REWRITE_TAC[SOURCE_GRADE_INFER_FUEL_MONOTONE;SOURCE_GRADE_WHNF_FUEL_MONOTONE] THEN
  DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `fuel:num` THEN
  ASM_REWRITE_TAC[SOURCE_INFER_BODY;SOURCE_BIND_INR]);;''', 1),
            (br'''    SOURCE_CACHED_INST_ONE;SOURCE_CACHED_ABSTRACT_ONE;SOURCE_CACHED_PURE_RUN;SOURCE_FRAME_LAM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `opened:kexpr`(X_CHOOSE_THEN `openst:source_cached_state`
    (CONJUNCTS_THEN2 (LABEL_TAC "opened") MP_TAC))) THEN
  REMOVE_THEN "opened" (fun th->REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `bt:kexpr`(X_CHOOSE_THEN `s1:source_cached_state`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `closed:kexpr`(X_CHOOSE_THEN `s2:source_cached_state`
    (CONJUNCTS_THEN2 (LABEL_TAC "closed") MP_TAC))) THEN
  REMOVE_THEN "closed" (fun th->REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `source_frame(SUC d)(source_inst1(EFVar d ty)0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedCallsSim mode env(source_cachedIOView r)(source_gradeCalls F mode)`
    ASSUME_TAC THENL
   [SUBGOAL_THEN `source_gradeCalls F mode=(\fuel.source_ioView(source_pureKnot mode fuel))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM;SOURCE_GRADE_CALLS];ALL_TAC] THEN
    MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
      `source_pureKnot mode`] SOURCE_CACHED_CALLS_SIM_IO) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(ISPECL [`F`;`mode:source_mode`;`env:kenv`;`source_cachedIOView r`;`SUC d`;
    `source_inst1(EFVar d ty)0 body`;`st:source_cached_state`;`bt:kexpr`;`s1:source_cached_state`]
    SOURCE_CACHED_GRADE_INFER_RUN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `fuel:num` ASSUME_TAC o REWRITE_RULE[SOURCE_FUEL_RUNS;SOURCE_GRADE_CALLS]))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;EXISTS_TAC `fuel:num`] THEN
  ASM_REWRITE_TAC[SOURCE_INFER_ONLY_BODY;SOURCE_INFER_BODY;SOURCE_BIND_INR]);;''',
             br'''    SOURCE_CACHED_INST_ONE;SOURCE_CACHED_ABSTRACT_ONE;SOURCE_CACHED_PURE_RUN;SOURCE_FRAME_LAM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame(SUC d)(source_inst1(EFVar d ty)0 body)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_OPEN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedCallsSim mode env(source_cachedIOView r)(source_gradeCalls F mode)` ASSUME_TAC THENL
   [SUBGOAL_THEN `source_gradeCalls F mode=(\fuel.source_ioView(source_pureKnot mode fuel))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM;SOURCE_GRADE_CALLS];ASM_MESON_TAC[SOURCE_CACHED_CALLS_SIM_IO]];ALL_TAC] THEN
  SUBGOAL_THEN `?bt.source_cachedCallInfer(source_cachedIOView r)(SUC d)(source_inst1(EFVar d ty)0 body)st=INR(bt,next) /\
    value=EForall ty(source_abstract1 d 0 bt)` (X_CHOOSE_THEN `bt:kexpr` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
    source_fuelRuns(\fuel.source_call_infer(source_gradeCalls F mode fuel)env(SUC d)
      (source_inst1(EFVar d ty)0 body))bt` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_GRADE_INFER_RUN];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_GRADE_CALLS;SOURCE_INFER_ONLY_BODY;SOURCE_INFER_BODY;SOURCE_BIND_INR]);;''', 1),
            (br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_IO_BODY;SOURCE_CACHED_INST_ONE;
    SOURCE_CACHED_BIND;SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND;SOURCE_FRAME_LET_PARTS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d(source_inst1 v 0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedCallsSim mode env(source_cachedIOView r)(source_gradeCalls F mode)`
    ASSUME_TAC THENL
   [SUBGOAL_THEN `source_gradeCalls F mode=(\fuel.source_ioView(source_pureKnot mode fuel))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM;SOURCE_GRADE_CALLS];ALL_TAC] THEN
    MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
      `source_pureKnot mode`] SOURCE_CACHED_CALLS_SIM_IO) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(ISPECL [`F`;`mode:source_mode`;`env:kenv`;`source_cachedIOView r`;`d:num`;
    `source_inst1 v 0 body`;`st:source_cached_state`;`value:kexpr`;`next:source_cached_state`]
    SOURCE_CACHED_GRADE_INFER_RUN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `fuel:num` ASSUME_TAC o REWRITE_RULE[SOURCE_FUEL_RUNS;SOURCE_GRADE_CALLS]))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;EXISTS_TAC `fuel:num`] THEN
  ASM_REWRITE_TAC[SOURCE_INFER_ONLY_BODY;SOURCE_INFER_BODY;SOURCE_BIND_INR]);;''',
             br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_IO_LET_RUN;SOURCE_FRAME_LET_PARTS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d(source_inst1 v 0 body)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_INSTANTIATE];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedCallsSim mode env(source_cachedIOView r)(source_gradeCalls F mode)` ASSUME_TAC THENL
   [SUBGOAL_THEN `source_gradeCalls F mode=(\fuel.source_ioView(source_pureKnot mode fuel))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM;SOURCE_GRADE_CALLS];ASM_MESON_TAC[SOURCE_CACHED_CALLS_SIM_IO]];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
    source_fuelRuns(\fuel.source_call_infer(source_gradeCalls F mode fuel)env d(source_inst1 v 0 body))value`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_GRADE_INFER_RUN;SOURCE_CACHED_IO_VIEW_FIELDS];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_GRADE_CALLS;SOURCE_INFER_ONLY_BODY;SOURCE_INFER_BODY;SOURCE_BIND_INR]);;''', 1),
            (br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_IO_BODY;SOURCE_CACHED_BIND_RUN;
    SOURCE_FRAME_PI_PARTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `tty:kexpr`(X_CHOOSE_THEN `s1:source_cached_state`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `wtty:kexpr`(X_CHOOSE_THEN `s2:source_cached_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tail")))) THEN
  SUBGOAL_THEN `?u.wtty=ESort u` (X_CHOOSE_THEN `u:klevel` SUBST_ALL_TAC) THENL
   [REMOVE_THEN "tail" MP_TAC THEN STRUCT_CASES_TAC(ISPEC `wtty:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_CACHED_THROW;distinctness "sum";distinctness "kexpr";injectivity "kexpr"] THEN
    MESON_TAC[];ALL_TAC] THEN
  REMOVE_THEN "tail" MP_TAC THEN
  REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_INST_ONE;SOURCE_CACHED_PURE_RUN;
    SOURCE_CACHED_ENSURE_SORT_RUN] THEN
  DISCH_THEN(X_CHOOSE_THEN `opened:kexpr`(X_CHOOSE_THEN `openst:source_cached_state`
    (CONJUNCTS_THEN2 (LABEL_TAC "opened") MP_TAC))) THEN
  REMOVE_THEN "opened" (fun th->REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `bt:kexpr`(X_CHOOSE_THEN `s3:source_cached_state`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:klevel`(X_CHOOSE_THEN `s4:source_cached_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN SUBST_ALL_TAC)))) THEN
  SUBGOAL_THEN `source_frame(SUC d)(source_inst1(EFVar d ty)0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedCallsSim mode env(source_cachedIOView r)(source_gradeCalls F mode)`
    ASSUME_TAC THENL
   [SUBGOAL_THEN `source_gradeCalls F mode=(\fuel.source_ioView(source_pureKnot mode fuel))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM;SOURCE_GRADE_CALLS];ALL_TAC] THEN
    MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
      `source_pureKnot mode`] SOURCE_CACHED_CALLS_SIM_IO) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(ISPECL [`F`;`mode:source_mode`;`env:kenv`;`source_cachedIOView r`;`d:num`;
    `ty:kexpr`;`st:source_cached_state`;`tty:kexpr`;`s1:source_cached_state`]
    SOURCE_CACHED_GRADE_INFER_RUN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  MP_TAC(ISPECL [`F`;`mode:source_mode`;`env:kenv`;`source_cachedIOView r`;`d:num`;
    `tty:kexpr`;`s1:source_cached_state`;`ESort u`;`s2:source_cached_state`]
    SOURCE_CACHED_GRADE_WHNF_RUN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  MP_TAC(ISPECL [`F`;`mode:source_mode`;`env:kenv`;`source_cachedIOView r`;`SUC d`;
    `source_inst1(EFVar d ty)0 body`;`s2:source_cached_state`;`bt:kexpr`;`s3:source_cached_state`]
    SOURCE_CACHED_GRADE_INFER_RUN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  MP_TAC(ISPECL [`F`;`mode:source_mode`;`env:kenv`;`source_cachedIOView r`;`SUC d`;
    `bt:kexpr`;`s3:source_cached_state`;`ESort v`;`s4:source_cached_state`]
    SOURCE_CACHED_GRADE_WHNF_RUN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL [`\fuel.source_call_infer(source_gradeCalls F mode fuel)env d ty`;
    `\fuel.source_call_whnf(source_gradeCalls F mode fuel)env d tty`;
    `\fuel.source_call_infer(source_gradeCalls F mode fuel)env(SUC d)(source_inst1(EFVar d ty)0 body)`;
    `\fuel.source_call_whnf(source_gradeCalls F mode fuel)env(SUC d)bt`;
    `tty:kexpr`;`ESort u`;`bt:kexpr`;`ESort v`]SOURCE_FUEL_RUNS_FOUR) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;
      MATCH_ACCEPT_TAC SOURCE_GRADE_INFER_FUEL_MONOTONE;
      MATCH_ACCEPT_TAC SOURCE_GRADE_WHNF_FUEL_MONOTONE];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fuel:num`(STRIP_ASSUME_TAC o REWRITE_RULE[SOURCE_GRADE_CALLS])) THEN
  EXISTS_TAC `fuel:num` THEN ASM_REWRITE_TAC[SOURCE_INFER_ONLY_BODY;SOURCE_INFER_BODY;
    SOURCE_BIND_INR;SOURCE_ENSURE_SORT]);;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedCallsSim mode env(source_cachedIOView r)(source_gradeCalls F mode)` ASSUME_TAC THENL
   [SUBGOAL_THEN `source_gradeCalls F mode=(\fuel.source_ioView(source_pureKnot mode fuel))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM;SOURCE_GRADE_CALLS];ASM_MESON_TAC[SOURCE_CACHED_CALLS_SIM_IO]];ALL_TAC] THEN
  SUBGOAL_THEN `?tty u bt v s1 s2 s3.
    source_cachedCallInfer(source_cachedIOView r)d ty st=INR(tty,s1) /\
    source_cachedCallWhnf(source_cachedIOView r)d tty s1=INR(ESort u,s2) /\
    source_cachedCallInfer(source_cachedIOView r)(SUC d)(source_inst1(EFVar d ty)0 body)s2=INR(bt,s3) /\
    source_cachedCallWhnf(source_cachedIOView r)(SUC d)bt s3=INR(ESort v,next) /\ value=ESort(LIMax u v)`
    (X_CHOOSE_THEN `tty:kexpr`(X_CHOOSE_THEN `u:klevel`(X_CHOOSE_THEN `bt:kexpr`
     (X_CHOOSE_THEN `v:klevel`(X_CHOOSE_THEN `s1:source_cached_state`
      (X_CHOOSE_THEN `s2:source_cached_state`(X_CHOOSE_THEN `s3:source_cached_state` STRIP_ASSUME_TAC))))))) THENL
   [FIRST_X_ASSUM(MP_TAC o check(fun th->can(find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_cachedInferIOBody" with _->false))(concl th))) THEN
    REWRITE_TAC[SOURCE_CACHED_INFER_IO_BODY;SOURCE_CACHED_BIND_RUN;
      SOURCE_CACHED_INST_ONE;SOURCE_CACHED_PURE_RUN;SOURCE_CACHED_ENSURE_SORT_RUN] THEN
    REPEAT STRIP_TAC THEN source_cached_bulk_step_match_tac THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_THROW;distinctness "sum"]) THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d ty /\ source_frame(SUC d)(source_inst1(EFVar d ty)0 body)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS;SOURCE_FRAME_OPEN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s1 /\ source_frame d tty /\
    source_fuelRuns(\fuel.source_call_infer(source_gradeCalls F mode fuel)env d ty)tty`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_GRADE_INFER_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s2 /\
    source_fuelRuns(\fuel.source_call_whnf(source_gradeCalls F mode fuel)env d tty)(ESort u)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_GRADE_WHNF_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s3 /\ source_frame(SUC d)bt /\
    source_fuelRuns(\fuel.source_call_infer(source_gradeCalls F mode fuel)env(SUC d)(source_inst1(EFVar d ty)0 body))bt`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_GRADE_INFER_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
    source_fuelRuns(\fuel.source_call_whnf(source_gradeCalls F mode fuel)env(SUC d)bt)(ESort v)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_GRADE_WHNF_RUN];ALL_TAC] THEN
  MP_TAC(ISPECL [`\fuel.source_call_infer(source_gradeCalls F mode fuel)env d ty`;
    `\fuel.source_call_whnf(source_gradeCalls F mode fuel)env d tty`;
    `\fuel.source_call_infer(source_gradeCalls F mode fuel)env(SUC d)(source_inst1(EFVar d ty)0 body)`;
    `\fuel.source_call_whnf(source_gradeCalls F mode fuel)env(SUC d)bt`;
    `tty:kexpr`;`ESort u`;`bt:kexpr`;`ESort v`]SOURCE_FUEL_RUNS_FOUR) THEN
  ASM_REWRITE_TAC[SOURCE_GRADE_INFER_FUEL_MONOTONE;SOURCE_GRADE_WHNF_FUEL_MONOTONE] THEN
  DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `fuel:num` THEN
  ASM_MESON_TAC[SOURCE_GRADE_CALLS;SOURCE_INFER_ONLY_BODY;SOURCE_INFER_BODY;SOURCE_ENSURE_SORT;SOURCE_BIND_INR]);;''', 1),
            (br'''  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `source_gradeCalls T mode=source_pureKnot mode` MP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;SOURCE_GRADE_CALLS];
    STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr"))] THEN
  DISCH_THEN(fun grade -> DISCH_THEN(fun fields ->
    let facts = CONJUNCTS fields in
    let sim = List.nth facts 0 and ok = List.nth facts 1 and lookup = List.nth facts 2
    and proj = List.nth facts 3 and frame = List.nth facts 4 and run = List.nth facts 5 in
    let call th = MATCH_MP th (end_itlist CONJ [sim;ok;frame;run]) in
    let direct th = ACCEPT_TAC(call th) in
    let app () = let th = call SOURCE_CACHED_APPLICATION_FULL_BODY_RUN in
      ACCEPT_TAC(CONJ (CONJUNCT1 th) (CONJUNCT2(CONJUNCT2 th))) in
    let fallback tag =
      let actual = run in
      let leaf th hs =
        let result = MATCH_MP th (end_itlist CONJ hs) in
        let pure = List.nth (List.rev (CONJUNCTS result)) 1 in
        CONJ_TAC THENL
         [ACCEPT_TAC(CONJUNCT1 result);
          EXISTS_TAC `0` THEN ACCEPT_TAC(REWRITE_RULE[ARITH_RULE `1=SUC 0`;SOURCE_KNOT_INFER_SLOT] pure)] in
      let project () =
        let calls = sim in
        let theorem = REWRITE_RULE[grade]
          (ISPECL [`T`;`mode:source_mode`] SOURCE_CACHED_PROJECTION_GRADE_BODY_RUN) in
        let result = MATCH_MP theorem (end_itlist CONJ [calls;ok;proj;frame;actual]) in
        REWRITE_TAC[SOURCE_INFER_FULL_BODY] THEN ACCEPT_TAC result in
      let sort () =
        let pair = REWRITE_RULE[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_PURE_RUN] actual in
        let returned,state = CONJ_PAIR pair in
        CONJ_TAC THENL
         [REWRITE_TAC[state] THEN ACCEPT_TAC ok;
          EXISTS_TAC `0` THEN REWRITE_TAC[SOURCE_INFER_FULL_BODY;SOURCE_INFER_BODY;returned]] in
      match tag with
      | "EBVar" -> CONTR_TAC(REWRITE_RULE[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_THROW;
                                          distinctness "sum"] actual)
      | "EFVar" -> leaf SOURCE_CACHED_INFER_FVAR_CORRECT [ok;actual]
      | "ESort" -> sort ()
      | "EConst" -> leaf SOURCE_CACHED_INFER_CONST_CORRECT [ok;lookup;actual]
      | "ELit" -> leaf SOURCE_CACHED_INFER_LITERAL_CORRECT [ok;lookup;actual]
      | "EProj" -> project ()
      | _ -> failwith "unknown inference constructor" in
    match fst(dest_const(fst(strip_comb(rand(concl frame))))) with
    | "EApp" -> app ()
    | "ELam" -> direct SOURCE_CACHED_LAM_ORIGINAL_BODY_RUN
    | "EForall" -> direct SOURCE_CACHED_PI_ORIGINAL_BODY_RUN
    | "ELet" -> direct SOURCE_CACHED_LET_ORIGINAL_BODY_RUN
    | tag -> fallback tag)));;''',
             br'''  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_gradeCalls T mode=source_pureKnot mode` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;SOURCE_GRADE_CALLS];ALL_TAC] THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_APPLICATION_FULL_BODY_RUN;SOURCE_CACHED_LAM_ORIGINAL_BODY_RUN;
    SOURCE_CACHED_PI_ORIGINAL_BODY_RUN;SOURCE_CACHED_LET_ORIGINAL_BODY_RUN]) THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_PROJECTION_GRADE_BODY_RUN;SOURCE_GRADE_CALLS;SOURCE_INFER_FULL_BODY]) THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_INFER_CONST_CORRECT;SOURCE_CACHED_INFER_FVAR_CORRECT;
    SOURCE_CACHED_INFER_LITERAL_CORRECT;SOURCE_KNOT_INFER_SLOT;ARITH_RULE `1=SUC 0`;SOURCE_INFER_FULL_BODY]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_THROW;SOURCE_CACHED_PURE;
    distinctness "sum";injectivity "sum";PAIR_EQ]) THEN
  ASM_REWRITE_TAC[SOURCE_INFER_FULL_BODY;SOURCE_INFER_BODY] THEN ASM_MESON_TAC[]);;''', 1),
            (br'''  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `source_gradeCalls F mode=(\fuel.source_ioView(source_pureKnot mode fuel))` MP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;SOURCE_GRADE_CALLS];
    STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr"))] THEN
  DISCH_THEN(fun grade -> DISCH_THEN(fun fields ->
    let facts = CONJUNCTS fields in
    let sim = List.nth facts 0 and ok = List.nth facts 1 and lookup = List.nth facts 2
    and proj = List.nth facts 3 and frame = List.nth facts 4 and run = List.nth facts 5 in
    let call th = MATCH_MP th (end_itlist CONJ [sim;ok;frame;run]) in
    let direct th = ACCEPT_TAC(call th) in
    let app () = let th = call SOURCE_CACHED_APPLICATION_IO_BODY_RUN in
      ACCEPT_TAC(CONJ (CONJUNCT1 th) (CONJUNCT2(CONJUNCT2 th))) in
    let fallback tag =
      let actual = REWRITE_RULE[SOURCE_CACHED_INFER_IO_BODY] run in
      let leaf th hs =
        let result = MATCH_MP th (end_itlist CONJ hs) in
        let pure = List.nth (List.rev (CONJUNCTS result)) 0 in
        CONJ_TAC THENL
         [ACCEPT_TAC(CONJUNCT1 result);
          EXISTS_TAC `0` THEN ACCEPT_TAC(REWRITE_RULE[ARITH_RULE `1=SUC 0`;SOURCE_KNOT_IO_SLOT] pure)] in
      let project () =
        let calls = MATCH_MP SOURCE_CACHED_CALLS_SIM_IO sim in
        let theorem = REWRITE_RULE[grade]
          (ISPECL [`F`;`mode:source_mode`] SOURCE_CACHED_PROJECTION_GRADE_BODY_RUN) in
        let result = MATCH_MP theorem (end_itlist CONJ [calls;ok;proj;frame;actual]) in
        REWRITE_TAC[SOURCE_INFER_ONLY_BODY] THEN ACCEPT_TAC result in
      let sort () =
        let pair = REWRITE_RULE[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_PURE_RUN] actual in
        let returned,state = CONJ_PAIR pair in
        CONJ_TAC THENL
         [REWRITE_TAC[state] THEN ACCEPT_TAC ok;
          EXISTS_TAC `0` THEN REWRITE_TAC[SOURCE_INFER_ONLY_BODY;SOURCE_INFER_BODY;returned]] in
      match tag with
      | "EBVar" -> CONTR_TAC(REWRITE_RULE[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_THROW;
                                          distinctness "sum"] actual)
      | "EFVar" -> leaf SOURCE_CACHED_INFER_FVAR_CORRECT [ok;actual]
      | "ESort" -> sort ()
      | "EConst" -> leaf SOURCE_CACHED_INFER_CONST_CORRECT [ok;lookup;actual]
      | "ELit" -> leaf SOURCE_CACHED_INFER_LITERAL_CORRECT [ok;lookup;actual]
      | "EProj" -> project ()
      | _ -> failwith "unknown inference constructor" in
    match fst(dest_const(fst(strip_comb(rand(concl frame))))) with
    | "EApp" -> app ()
    | "ELam" -> direct SOURCE_CACHED_IO_LAM_BODY_RUN
    | "EForall" -> direct SOURCE_CACHED_IO_PI_BODY_RUN
    | "ELet" -> direct SOURCE_CACHED_IO_LET_BODY_RUN
    | tag -> fallback tag)));;''',
             br'''  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_gradeCalls F mode=(\fuel.source_ioView(source_pureKnot mode fuel))` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;SOURCE_GRADE_CALLS];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedCallsSim mode env(source_cachedIOView r)(source_gradeCalls F mode)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CACHED_CALLS_SIM_IO];ALL_TAC] THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_APPLICATION_IO_BODY_RUN;SOURCE_CACHED_IO_LAM_BODY_RUN;
    SOURCE_CACHED_IO_PI_BODY_RUN;SOURCE_CACHED_IO_LET_BODY_RUN]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_INFER_IO_BODY]) THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_PROJECTION_GRADE_BODY_RUN;SOURCE_CACHED_CALLS_SIM_IO;
    SOURCE_GRADE_CALLS;SOURCE_INFER_ONLY_BODY]) THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_INFER_CONST_CORRECT;SOURCE_CACHED_INFER_FVAR_CORRECT;
    SOURCE_CACHED_INFER_LITERAL_CORRECT;SOURCE_KNOT_IO_SLOT;ARITH_RULE `1=SUC 0`;SOURCE_INFER_ONLY_BODY]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_THROW;SOURCE_CACHED_PURE;
    distinctness "sum";injectivity "sum";PAIR_EQ]) THEN
  ASM_REWRITE_TAC[SOURCE_INFER_ONLY_BODY;SOURCE_INFER_BODY] THEN ASM_MESON_TAC[]);;''', 1),
        ]),
    'Source_cached_binder_simulation': (
        'c38669fd95e6b79c7f21b78f1f3b1d680f0894d7d340cb422b8d71a7f9d0a5cc',
        [
            (br'''  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (X_CHOOSE_THEN `tty:kexpr`(X_CHOOSE_THEN `u:klevel`
        (X_CHOOSE_THEN `afterTy:source_cached_state`
          (X_CHOOSE_THEN `afterSort:source_cached_state` STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;`ty:kexpr`;
    `st:source_cached_state`;`tty:kexpr`;`afterTy:source_cached_state`]
    SOURCE_CACHED_INFER_RUN_LOCAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;`tty:kexpr`;
    `afterTy:source_cached_state`;`ESort u`;`afterSort:source_cached_state`]
    SOURCE_CACHED_WHNF_RUN_LOCAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  SUBGOAL_THEN `source_frame(d+1)(source_instantiateList(REVERSE[EFVar d ty])body 0)`
    ASSUME_TAC THENL
   [REWRITE_TAC[REVERSE;APPEND;SOURCE_INSTANTIATE_LIST_SINGLE;ARITH_RULE `d+1=SUC d`] THEN
    MATCH_MP_TAC SOURCE_FRAME_OPEN THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL [`source_cachedPeelFuel`;`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
    `d:num`;`body:kexpr`;`1`;`[EFVar d ty]`;`[ty:kexpr]`;`afterSort:source_cached_state`;
    `value:kexpr`;`next:source_cached_state`] SOURCE_CACHED_LAMS_LOOP_FROM_RECURSIVE_CALLS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `bulkfuel:num` ASSUME_TAC o REWRITE_RULE[REVERSE;APPEND;SOURCE_FUEL_RUNS])) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`source_cachedPeelFuel`;`bulkfuel:num`;
    `d:num`;`ty:kexpr`;`body:kexpr`;`value:kexpr`;`tty:kexpr`;`u:klevel`]
    SOURCE_BULK_LAMS_INITIAL_CHAINED_BODY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fuel:num` (LABEL_TAC "run") o REWRITE_RULE[SOURCE_FUEL_RUNS]) THEN
  MP_TAC(SPEC `fuel:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THENL
   [REMOVE_THEN "run" MP_TAC THEN REWRITE_TAC[SOURCE_KNOT_ZERO_NEVER_INFERS];
    EXISTS_TAC `n:num` THEN REMOVE_THEN "run" (ACCEPT_TAC o REWRITE_RULE[SOURCE_KNOT_INFER_SLOT])]);;''',
             br'''  STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedOK mode env afterTy /\ source_frame d tty /\
    source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d ty)tty`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterSort /\
    source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d tty)(ESort u)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(d+1)(source_instantiateList(REVERSE[EFVar d ty])body 0)`
    ASSUME_TAC THENL
   [REWRITE_TAC[REVERSE;APPEND;SOURCE_INSTANTIATE_LIST_SINGLE;ARITH_RULE `d+1=SUC d`] THEN
    ASM_MESON_TAC[SOURCE_FRAME_OPEN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
    source_fuelRuns(\fuel.source_bulkLamsLoop source_cachedPeelFuel(source_pureKnot mode fuel)
      env d body 1[EFVar d ty][ty])value` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`source_cachedPeelFuel`;`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
     `d:num`;`body:kexpr`;`1`;`[EFVar d ty]`;`[ty:kexpr]`;`afterSort:source_cached_state`;
     `value:kexpr`;`next:source_cached_state`]SOURCE_CACHED_LAMS_LOOP_FROM_RECURSIVE_CALLS) THEN
    ASM_REWRITE_TAC[REVERSE;APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d(ELam ty body))value`
    MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_BULK_LAMS_INITIAL_CHAINED_BODY];
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`)] THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `fuel:num`num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_KNOT_ZERO_NEVER_INFERS];
    EXISTS_TAC `n:num` THEN ASM_MESON_TAC[SOURCE_KNOT_INFER_SLOT]]);;''', 1),
            (br'''  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (X_CHOOSE_THEN `tty:kexpr`(X_CHOOSE_THEN `u:klevel`
        (X_CHOOSE_THEN `afterTy:source_cached_state`
          (X_CHOOSE_THEN `afterSort:source_cached_state` STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;`ty:kexpr`;
    `st:source_cached_state`;`tty:kexpr`;`afterTy:source_cached_state`]
    SOURCE_CACHED_INFER_RUN_LOCAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;`tty:kexpr`;
    `afterTy:source_cached_state`;`ESort u`;`afterSort:source_cached_state`]
    SOURCE_CACHED_WHNF_RUN_LOCAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  SUBGOAL_THEN `source_frame(d+1)(source_instantiateList(REVERSE[EFVar d ty])body 0)`
    ASSUME_TAC THENL
   [REWRITE_TAC[REVERSE;APPEND;SOURCE_INSTANTIATE_LIST_SINGLE;ARITH_RULE `d+1=SUC d`] THEN
    MATCH_MP_TAC SOURCE_FRAME_OPEN THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL [`source_cachedPeelFuel`;`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
    `d:num`;`body:kexpr`;`1`;`[EFVar d ty]`;`[u:klevel]`;`afterSort:source_cached_state`;
    `value:kexpr`;`next:source_cached_state`] SOURCE_CACHED_PIS_LOOP_FROM_RECURSIVE_CALLS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `bulkfuel:num` ASSUME_TAC o REWRITE_RULE[REVERSE;APPEND;SOURCE_FUEL_RUNS])) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`source_cachedPeelFuel`;`bulkfuel:num`;
    `d:num`;`ty:kexpr`;`body:kexpr`;`value:kexpr`;`tty:kexpr`;`u:klevel`]
    SOURCE_BULK_PIS_INITIAL_CHAINED_BODY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fuel:num` (LABEL_TAC "run") o REWRITE_RULE[SOURCE_FUEL_RUNS]) THEN
  MP_TAC(SPEC `fuel:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THENL
   [REMOVE_THEN "run" MP_TAC THEN REWRITE_TAC[SOURCE_KNOT_ZERO_NEVER_INFERS];
    EXISTS_TAC `n:num` THEN REMOVE_THEN "run" (ACCEPT_TAC o REWRITE_RULE[SOURCE_KNOT_INFER_SLOT])]);;''',
             br'''  STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedOK mode env afterTy /\ source_frame d tty /\
    source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d ty)tty`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterSort /\
    source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d tty)(ESort u)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(d+1)(source_instantiateList(REVERSE[EFVar d ty])body 0)`
    ASSUME_TAC THENL
   [REWRITE_TAC[REVERSE;APPEND;SOURCE_INSTANTIATE_LIST_SINGLE;ARITH_RULE `d+1=SUC d`] THEN
    ASM_MESON_TAC[SOURCE_FRAME_OPEN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
    source_fuelRuns(\fuel.source_bulkPisLoop source_cachedPeelFuel(source_pureKnot mode fuel)
      env d body 1[EFVar d ty][u])value` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`source_cachedPeelFuel`;`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
     `d:num`;`body:kexpr`;`1`;`[EFVar d ty]`;`[u:klevel]`;`afterSort:source_cached_state`;
     `value:kexpr`;`next:source_cached_state`]SOURCE_CACHED_PIS_LOOP_FROM_RECURSIVE_CALLS) THEN
    ASM_REWRITE_TAC[REVERSE;APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d(EForall ty body))value`
    MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_BULK_PIS_INITIAL_CHAINED_BODY];
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`)] THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `fuel:num`num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_KNOT_ZERO_NEVER_INFERS];
    EXISTS_TAC `n:num` THEN ASM_MESON_TAC[SOURCE_KNOT_INFER_SLOT]]);;''', 1),
        ]),
    'Source_cached_effect_simulation': (
        '27e2d7c8cea1a8b35310b1067bdee012c3f03550a0ed0773a10ebb0889d0fdfb',
        [
            (br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_CALLS_SIM] THEN
  DISCH_THEN(fun fields ->
    let calls = CONJUNCTS fields in
    let lane tag =
      REWRITE_TAC[SOURCE_CACHED_UNARY_CALL;SOURCE_CACHED_UNARY_PURE;SOURCE_CACHED_IO_VIEW_FIELDS;
        SOURCE_IO_VIEW;SOURCE_CALL_WHNFCORE;SOURCE_CALL_WHNF;SOURCE_CALL_INFER;SOURCE_CALL_INFERIO] THEN
      ACCEPT_TAC(REWRITE_RULE[SOURCE_CACHED_UNARY_CALL;SOURCE_CACHED_UNARY_PURE]
        (SPEC tag (List.nth calls 0))) in
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC source_memo_lane_INDUCT THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `flag:bool` THEN lane `SourceMemoCore flag`;
        lane `SourceMemoWhnf`; lane `SourceMemoIO`; lane `SourceMemoIO`];
      REWRITE_TAC[SOURCE_CACHED_IO_VIEW_FIELDS;SOURCE_IO_VIEW;SOURCE_CALL_DEFEQ] THEN
      ACCEPT_TAC(List.nth calls 1);
      REWRITE_TAC[SOURCE_CACHED_IO_VIEW_FIELDS;SOURCE_IO_VIEW;SOURCE_CALL_DEFEQE] THEN
      ACCEPT_TAC(List.nth calls 2)]));;''',
             br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_CALLS_SIM] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC source_memo_lane_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_CACHED_UNARY_CALL;SOURCE_CACHED_UNARY_PURE;SOURCE_CACHED_IO_VIEW_FIELDS;
     SOURCE_IO_VIEW;SOURCE_CALL_WHNFCORE;SOURCE_CALL_WHNF;SOURCE_CALL_INFER;SOURCE_CALL_INFERIO] THEN
    ASM_MESON_TAC[SOURCE_CACHED_UNARY_CALL;SOURCE_CACHED_UNARY_PURE];
    REWRITE_TAC[SOURCE_CACHED_IO_VIEW_FIELDS;SOURCE_IO_VIEW;SOURCE_CALL_DEFEQ] THEN ASM_MESON_TAC[];
    REWRITE_TAC[SOURCE_CACHED_IO_VIEW_FIELDS;SOURCE_IO_VIEW;SOURCE_CALL_DEFEQE] THEN ASM_MESON_TAC[]]);;''', 1),
        ]),
    'Source_cached_bulk_loop_simulation': (
        'e26d28ec24e5e656a73951e9bbf7e0ed9c0c041687cdb661b3a81bc63dd4476d',
        [
            (br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC `t:kexpr`(cases "kexpr")) THEN
  (fun g -> if can (source_cached_bulk_raw_constructor "ELam") g then
   (FIRST_ASSUM(MP_TAC o MATCH_MP SOURCE_CACHED_LAMS_STEP_TRACE) THEN
    DISCH_THEN(X_CHOOSE_THEN `tty:kexpr`(X_CHOOSE_THEN `u:klevel`
      (X_CHOOSE_THEN `s1:source_cached_state`(X_CHOOSE_THEN `s2:source_cached_state` STRIP_ASSUME_TAC)))) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SOURCE_BULK_LAM_OPEN_FRAME) THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN
    MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d+k:num`;
      `source_instantiateList(REVERSE fvs)a0 0`;`st:source_cached_state`;`tty:kexpr`;
      `s1:source_cached_state`] SOURCE_CACHED_INFER_RUN_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d+k:num`;
      `tty:kexpr`;`s1:source_cached_state`;`ESort u`;`s2:source_cached_state`]
      SOURCE_CACHED_WHNF_RUN_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    (fun ((asl,w)as g)->
    let step th=let head,args=strip_comb(lhs(concl th)) in
      if fst(dest_const head)="source_cachedInferLams" && length args=8 && is_var(hd args)
      then args else failwith "recursive loop" in
    let args=tryfind step (map snd asl) in
    FIRST_X_ASSUM(MP_TAC o SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
      `d:num`;List.nth args 3;List.nth args 4;List.nth args 5;List.nth args 6;
      `s2:source_cached_state`;`value:kexpr`;`next:source_cached_state`])g) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[REVERSE_APPEND;REVERSE;APPEND;ADD_CLAUSES]) THEN
    ASM_REWRITE_TAC[REVERSE_APPEND;REVERSE;APPEND;ADD_CLAUSES] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_BULK_LAMS_STEP_JOIN THEN
    MAP_EVERY EXISTS_TAC [`tty:kexpr`;`u:klevel`] THEN
    ASM_REWRITE_TAC[])g
   else
    (RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_INFER_LAMS]) THEN
     ASM_REWRITE_TAC[SOURCE_BULK_LAMS_LOOP] THEN
     MATCH_MP_TAC SOURCE_CACHED_LAMS_LEAF_FROM_RECURSIVE_CALLS THEN
     MAP_EVERY EXISTS_TAC [`r:source_cached_calls`;`st:source_cached_state`] THEN
     ASM_REWRITE_TAC[])g));;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN STRUCT_CASES_TAC(ISPEC `t:kexpr`(cases "kexpr")) THEN
  FIRST
   [source_cached_bulk_raw_constructor "ELam" THEN
    ASM_MESON_TAC[SOURCE_CACHED_LAMS_STEP_TRACE;SOURCE_CACHED_INFER_RUN_LOCAL;
     SOURCE_CACHED_WHNF_RUN_LOCAL;SOURCE_BULK_LAM_OPEN_FRAME;SOURCE_BULK_LAMS_STEP_JOIN;
     REVERSE_APPEND;REVERSE;APPEND;ADD_CLAUSES];
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_INFER_LAMS]) THEN
    ASM_REWRITE_TAC[SOURCE_BULK_LAMS_LOOP] THEN
    ASM_MESON_TAC[SOURCE_CACHED_LAMS_LEAF_FROM_RECURSIVE_CALLS]]);;''', 1),
            (br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC `t:kexpr`(cases "kexpr")) THEN
  (fun g -> if can (source_cached_bulk_raw_constructor "EForall") g then
   (FIRST_ASSUM(MP_TAC o MATCH_MP SOURCE_CACHED_PIS_STEP_TRACE) THEN
    DISCH_THEN(X_CHOOSE_THEN `tty:kexpr`(X_CHOOSE_THEN `u:klevel`
      (X_CHOOSE_THEN `s1:source_cached_state`(X_CHOOSE_THEN `s2:source_cached_state` STRIP_ASSUME_TAC)))) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SOURCE_BULK_PI_OPEN_FRAME) THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN
    MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d+k:num`;
      `source_instantiateList(REVERSE fvs)a0 0`;`st:source_cached_state`;`tty:kexpr`;
      `s1:source_cached_state`] SOURCE_CACHED_INFER_RUN_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d+k:num`;
      `tty:kexpr`;`s1:source_cached_state`;`ESort u`;`s2:source_cached_state`]
      SOURCE_CACHED_WHNF_RUN_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    (fun ((asl,w)as g)->
    let step th=let head,args=strip_comb(lhs(concl th)) in
      if fst(dest_const head)="source_cachedInferPis" && length args=8 && is_var(hd args)
      then args else failwith "recursive loop" in
    let args=tryfind step (map snd asl) in
    FIRST_X_ASSUM(MP_TAC o SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
      `d:num`;List.nth args 3;List.nth args 4;List.nth args 5;List.nth args 6;
      `s2:source_cached_state`;`value:kexpr`;`next:source_cached_state`])g) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[REVERSE_APPEND;REVERSE;APPEND;ADD_CLAUSES]) THEN
    ASM_REWRITE_TAC[REVERSE_APPEND;REVERSE;APPEND;ADD_CLAUSES] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_BULK_PIS_STEP_JOIN THEN
    MAP_EVERY EXISTS_TAC [`tty:kexpr`;`u:klevel`] THEN
    ASM_REWRITE_TAC[])g
   else
    (RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_INFER_PIS]) THEN
     ASM_REWRITE_TAC[SOURCE_BULK_PIS_LOOP] THEN
     MATCH_MP_TAC SOURCE_CACHED_PIS_LEAF_FROM_RECURSIVE_CALLS THEN
     MAP_EVERY EXISTS_TAC [`r:source_cached_calls`;`st:source_cached_state`] THEN
     ASM_REWRITE_TAC[])g));;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN STRUCT_CASES_TAC(ISPEC `t:kexpr`(cases "kexpr")) THEN
  FIRST
   [source_cached_bulk_raw_constructor "EForall" THEN
    ASM_MESON_TAC[SOURCE_CACHED_PIS_STEP_TRACE;SOURCE_CACHED_INFER_RUN_LOCAL;
     SOURCE_CACHED_WHNF_RUN_LOCAL;SOURCE_BULK_PI_OPEN_FRAME;SOURCE_BULK_PIS_STEP_JOIN;
     REVERSE_APPEND;REVERSE;APPEND;ADD_CLAUSES];
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_INFER_PIS]) THEN
    ASM_REWRITE_TAC[SOURCE_BULK_PIS_LOOP] THEN
    ASM_MESON_TAC[SOURCE_CACHED_PIS_LEAF_FROM_RECURSIVE_CALLS]]);;''', 1),
        ]),
    'Source_cached_call_composition': (
        '8e7100f174234d1891343ffd0d95f5192f6bab4db49dcfb1c9deb24f04a2edb9',
        [
            (br'''  DISCH_THEN(fun sim ->
    MAP_EVERY X_GEN_TAC [`st:source_cached_state`;`value:klevel`;`next:source_cached_state`] THEN
    STRIP_TAC THEN MP_TAC(SPECL [`st:source_cached_state`;`ESort value`;`next:source_cached_state`] sim)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_TAC `fuel:num`))) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `fuel:num` THEN
  ASM_REWRITE_TAC[SOURCE_ENSURE_SORT;SOURCE_BIND_INR]);;''',
             br'''  REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_ENSURE_SORT;SOURCE_BIND_SUCCESS] THEN
  MESON_TAC[SOURCE_BIND_INR]);;''', 1),
            (br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
    `source_pureKnot mode`;`d:num`;`e:kexpr`] SOURCE_CACHED_SORT_CALL_SIM) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_RESULT_SIM] THEN
  DISCH_THEN(MP_TAC o SPECL [`st:source_cached_state`;`value:klevel`;
    `next:source_cached_state`]) THEN ASM_REWRITE_TAC[]);;''',
             br'''  MESON_TAC[SOURCE_CACHED_SORT_CALL_SIM;SOURCE_CACHED_RESULT_SIM]);;''', 1),
            (br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
    `source_pureKnot mode`;`d:num`;`e:kexpr`] SOURCE_CACHED_INFER_CALL_SIM) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_RESULT_SIM] THEN
  DISCH_THEN(MP_TAC o SPECL [`st:source_cached_state`;`value:kexpr`;
    `next:source_cached_state`]) THEN ASM_REWRITE_TAC[]);;''',
             br'''  MESON_TAC[SOURCE_CACHED_INFER_CALL_SIM;SOURCE_CACHED_RESULT_SIM]);;''', 1),
        ]),
    'Source_binder_chained_inference': (
        'd7bc65b593bfc52d3ad0a7f1720a3fcbc2bbedcb6d45e1e1fa7ea212f90d3335',
        [
            (br'''  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_KNOT_LAM_CHAINED_RUN THEN
  MAP_EVERY EXISTS_TAC [`tty:kexpr`;`u:klevel`] THEN ASM_REWRITE_TAC[]);;''',
             br'''  ASM_MESON_TAC[SOURCE_KNOT_LAM_CHAINED_RUN]);;''', 1),
            (br'''   ARITH_RULE `d+1=SUC d`] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_KNOT_PI_CHAINED_RUN THEN
  MAP_EVERY EXISTS_TAC [`tty:kexpr`;`bt:kexpr`] THEN ASM_REWRITE_TAC[]);;''',
             br'''   ARITH_RULE `d+1=SUC d`] THEN ASM_MESON_TAC[SOURCE_KNOT_PI_CHAINED_RUN]);;''', 1),
            (br'''    DISCH_THEN(X_CHOOSE_THEN `fuel:num` (STRIP_ASSUME_TAC o REWRITE_RULE[])) THEN''',
             br'''    DISCH_THEN(X_CHOOSE_THEN `fuel:num` STRIP_ASSUME_TAC) THEN''', 2),
            (br'''  (fun g -> if can source_cached_bulk_step_match_tac g then
   (source_cached_bulk_step_match_tac THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_FAIL;distinctness "sum"]) THEN
    TRY(FIRST_ASSUM CONTR_TAC) THEN
    (fun ((asl,w)as g)->
    let step th=let head,args=strip_comb(lhs(concl th)) in
      if fst(dest_const head)="source_bulkLamsLoop" && length args=8 && is_var(hd args)
      then args else failwith "recursive loop" in
    let args=tryfind step (map snd asl) in
    FIRST_X_ASSUM(MP_TAC o SPECL [`mode:source_mode`;`env:kenv`;`fuel:num`;
      `d:num`;List.nth args 4;List.nth args 5;List.nth args 6;List.nth args 7;
      `value:kexpr`])g) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_INSTANTIATE_LIST_CONS;ADD_CLAUSES;SOURCE_LAMS_REBUILD_CHAINED_STEP]) THEN
    ASM_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_LAM] THEN
    EXISTS_TAC `EForall (source_instantiateList fvs a0 0)
      (source_abstract1 (d+k) 0 bt)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_KNOT_LAM_CHAINED_RUN THEN
    MAP_EVERY EXISTS_TAC [`x:kexpr`;`a:klevel`] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SOURCE_FUEL_RUNS] THEN
    CONJ_TAC THEN EXISTS_TAC `fuel:num` THEN ASM_REWRITE_TAC[])g
   else ASM_MESON_TAC[SOURCE_BULK_LAMS_LEAF_RUN;SOURCE_FUEL_RUNS]g));;''',
             br'''  TRY(ASM_MESON_TAC[SOURCE_BULK_LAMS_LEAF_RUN;SOURCE_FUEL_RUNS]) THEN
  source_cached_bulk_step_match_tac THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_FAIL;distinctness "sum"]) THEN
  ASM_MESON_TAC[SOURCE_KNOT_LAM_CHAINED_RUN;SOURCE_LAMS_REBUILD_CHAINED_STEP;
   SOURCE_INSTANTIATE_LIST_LAM;SOURCE_INSTANTIATE_LIST_CONS;ONE;ADD_CLAUSES;SOURCE_FUEL_RUNS]);;''', 1),
            (br'''  (fun g -> if can source_cached_bulk_step_match_tac g then
   (source_cached_bulk_step_match_tac THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_FAIL;distinctness "sum"]) THEN
    TRY(FIRST_ASSUM CONTR_TAC) THEN
    (fun ((asl,w)as g)->
    let step th=let head,args=strip_comb(lhs(concl th)) in
      if fst(dest_const head)="source_bulkPisLoop" && length args=8 && is_var(hd args)
      then args else failwith "recursive loop" in
    let args=tryfind step (map snd asl) in
    FIRST_X_ASSUM(MP_TAC o SPECL [`mode:source_mode`;`env:kenv`;`fuel:num`;
      `d:num`;List.nth args 4;List.nth args 5;List.nth args 6;List.nth args 7;
      `value:kexpr`])g) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_INSTANTIATE_LIST_CONS;ADD_CLAUSES;SOURCE_BULK_PIS_REBUILD]) THEN
    ASM_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_PI] THEN
    MAP_EVERY EXISTS_TAC [`ESort(LIMax a v)`;`LIMax a v`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_KNOT_PI_CHAINED_RUN THEN
      MAP_EVERY EXISTS_TAC [`x:kexpr`;`bt:kexpr`] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SOURCE_FUEL_RUNS] THEN
      CONJ_TAC THEN EXISTS_TAC `fuel:num` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `2` THEN
      MATCH_ACCEPT_TAC SOURCE_WHNF_SORT_AT_TWO])g
   else ASM_MESON_TAC[SOURCE_BULK_PIS_LEAF_RUN;SOURCE_FUEL_RUNS]g));;''',
             br'''  TRY(ASM_MESON_TAC[SOURCE_BULK_PIS_LEAF_RUN;SOURCE_FUEL_RUNS]) THEN
  source_cached_bulk_step_match_tac THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_FAIL;distinctness "sum"]) THEN
  ASM_MESON_TAC[SOURCE_KNOT_PI_CHAINED_RUN;SOURCE_WHNF_SORT_AT_TWO;SOURCE_BULK_PIS_REBUILD;
   SOURCE_INSTANTIATE_LIST_PI;SOURCE_INSTANTIATE_LIST_CONS;ONE;ADD_CLAUSES;SOURCE_FUEL_RUNS]);;''', 1),
        ]),
    'Source_cached_constant_reads': (
        '0fbfb20785d15a6801d2325e058a7834a989d44d7747001de6f100d86cb77939',
        [
            (b'STRUCT_CASES_THEN (fun th -> ASSUME_TAC th THEN SUBST1_TAC th)\n         (ISPEC(mk_comb',
             b'STRUCT_CASES_TAC(ISPEC(mk_comb', 1),
            (b'DISJ_CASES_THEN2 SUBST1_TAC\n      (X_CHOOSE_THEN `ci:constant_info` (fun th -> ASSUME_TAC th THEN SUBST1_TAC th))',
             b'DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `ci:constant_info` ASSUME_TAC)', 2),
            (b'STRUCT_CASES_THEN (fun th -> ASSUME_TAC th THEN SUBST1_TAC th)\n      (ISPEC `source_indexedFind fe n`',
             b'STRUCT_CASES_TAC(ISPEC `source_indexedFind fe n`', 1),
            (b'STRUCT_CASES_THEN (fun th -> ASSUME_TAC th THEN SUBST1_TAC th)\n    (ISPEC `source_cached',
             b'STRUCT_CASES_TAC(ISPEC `source_cached', 3),
            (b'STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC `ci:constant_info`',
             b'STRUCT_CASES_TAC(ISPEC `ci:constant_info`', 2),
        ]),
    'Source_cached_constant_effects': (
        '183b1335d245e39675a887ffc742063674c59c4429b1da0d3df0cf9f8ec1c142',
        [
            (b'STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC `ci:constant_info`',
             b'STRUCT_CASES_TAC(ISPEC `ci:constant_info`', 2),
        ]),
    'Source_cached_bulk_leaf_simulation': (
        'a4ae0098812e277283e51d17bb9e69ef855aa8f96b48a98a7b0f232683d90d1e',
        [
            (br'''  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d+k:num`;
    `source_instantiateList(REVERSE fvs)t 0`;`st:source_cached_state`;`bt:kexpr`;
    `next:source_cached_state`] SOURCE_CACHED_INFER_RUN_LOCAL) THEN
  ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_BULK_LAMS_LEAF_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_TAC `fuel:num`))) THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`fuel:num`;`bt:kexpr`] THEN
  ASM_REWRITE_TAC[]);;''',
             br'''  SUBGOAL_THEN `source_cachedOK mode env next /\
    source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env(d+k)
     (source_instantiateList(REVERSE fvs)t 0))bt` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_INFER_RUN_LOCAL];
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_BULK_LAMS_LEAF_RUN] THEN
    ASM_MESON_TAC[SOURCE_FUEL_RUNS]]);;''', 1),
            (br'''  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d+k:num`;
    `source_instantiateList(REVERSE fvs)t 0`;`st:source_cached_state`;`bt:kexpr`;
    `interim:source_cached_state`] SOURCE_CACHED_INFER_RUN_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d+k:num`;
    `bt:kexpr`;`interim:source_cached_state`;`ESort v`;`next:source_cached_state`]
    SOURCE_CACHED_WHNF_RUN_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_BULK_PIS_LEAF_WITNESS THEN EXISTS_TAC `bt:kexpr` THEN
  ASM_REWRITE_TAC[]);;''',
             br'''  SUBGOAL_THEN `source_cachedOK mode env interim /\ source_frame(d+k)bt /\
    source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env(d+k)
     (source_instantiateList(REVERSE fvs)t 0))bt` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
    source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env(d+k)bt)(ESort v)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BULK_PIS_LEAF_WITNESS]);;''', 1),
            (b'ASM_REWRITE_TAC[SOURCE_CACHED_INFER_PIS_LEAF;SOURCE_CACHED_BIND;SOURCE_CACHED_INST_REV;\n     SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND;SOURCE_CACHED_PIS_OUT_EXACT]]);;',
             b'ASM_REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PIS_OUT_EXACT;\n     SOURCE_CACHED_PURE_RUN;injectivity "sum";PAIR_EQ] THEN ASM_MESON_TAC[]]);;', 1),
            (b'REPEAT GEN_TAC THEN EQ_TAC THENL\n   [REWRITE_TAC[SOURCE_CACHED_INFER_PIS_LEAF;SOURCE_CACHED_BIND_RUN;\n     SOURCE_CACHED_INST_REV_RUN] THEN REPEAT STRIP_TAC THEN',
             b'REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_PIS_LEAF;SOURCE_CACHED_BIND_RUN;\n   SOURCE_CACHED_INST_REV_RUN] THEN EQ_TAC THENL\n   [REPEAT STRIP_TAC THEN', 1),
            (b'STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC scrutinee(cases "kexpr"))g',
             b'STRUCT_CASES_TAC(ISPEC scrutinee(cases "kexpr"))g', 1),
        ]),
    'Source_cached_bulk_step_joins': (
        'e2e2e43924d0ffc914226baf12e583906f5bba5e9d757ad39cc3d24dccf57c73',
        [
            (br'''    DISCH_THEN(X_CHOOSE_THEN `fuel:num` (STRIP_ASSUME_TAC o REWRITE_RULE[])) THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_BULK_LAMS_LOOP;LET_DEF;LET_END_DEF;SOURCE_BIND_INR]]);;''',
             br'''    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_BULK_LAMS_LOOP;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS] THEN
    MESON_TAC[SOURCE_BIND_INR]]);;''', 1),
            (br'''    DISCH_THEN(X_CHOOSE_THEN `fuel:num` (STRIP_ASSUME_TAC o REWRITE_RULE[])) THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_BULK_PIS_LOOP;LET_DEF;LET_END_DEF;SOURCE_BIND_INR]]);;''',
             br'''    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_BULK_PIS_LOOP;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS] THEN
    MESON_TAC[SOURCE_BIND_INR]]);;''', 1),
            (b'STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC scrutinee(cases "kexpr"))g',
             b'STRUCT_CASES_TAC(ISPEC scrutinee(cases "kexpr"))g', 1),
        ]),
    'Source_cached_bulk_mirrors': (
        '6352f94ab3ece6dff4b3b2c8283059919a148b63ace77767e53d0d54d5db177d',
        [
            (b'STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC `w:kexpr`(cases "kexpr")) THEN\n    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_FAIL;distinctness "sum";injectivity "sum"]) THEN\n    ASM_MESON_TAC[];\n    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_BULK_PIS_LEAF;SOURCE_BIND_INR]]);;',
             b'MP_TAC(ISPEC `w:kexpr`(cases "kexpr")) THEN STRIP_TAC THEN\n    ASM_REWRITE_TAC[SOURCE_FAIL;distinctness "sum";injectivity "sum"] THEN ASM_MESON_TAC[];\n    MESON_TAC[SOURCE_BIND_INR]]);;', 1),
            (b'REPEAT GEN_TAC THEN EQ_TAC THENL\n   [REWRITE_TAC[SOURCE_BULK_PIS_LEAF;SOURCE_BIND_SUCCESS] THEN\n    DISCH_THEN',
             b'REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BULK_PIS_LEAF;SOURCE_BIND_SUCCESS] THEN\n  EQ_TAC THENL\n   [DISCH_THEN', 1),
        ]),
    'Source_cached_key_depth': (
        'db732568df1e63a611ee14bd7edc6e26b7dda563bc31b618561fd2e0aadf257a',
        [
            (b'STRUCT_CASES_THEN ASSUME_TAC (ISPEC `(f:num->kexpr->source_error+kexpr)d e`(cases "sum")) THEN',
             b'STRUCT_CASES_TAC(ISPEC `(f:num->kexpr->source_error+kexpr)d e`(cases "sum")) THEN', 1),
        ]),
    'Source_cached_memo_lanes': (
        '04efbc86b37485fb5ae87d5e0750e6fc575a889d9e04270caa267e0f22c2d91e',
        [
            (b'''   [DISCH_THEN(fun fields ->
      let lanes = CONJUNCTS fields in
      let use_lane i = ACCEPT_TAC(List.nth lanes i) in
      let ordinary i =
        REWRITE_TAC[SOURCE_MODE_UNARY;SOURCE_CACHED_UNARY_PURE] THEN use_lane i in
      CONJ_TAC THENL
       [MATCH_MP_TAC source_memo_lane_INDUCT THEN REPEAT CONJ_TAC THENL
         [X_GEN_TAC `flag:bool` THEN BOOL_CASES_TAC `flag:bool` THEN
          REWRITE_TAC[SOURCE_MODE_UNARY;SOURCE_CACHED_UNARY_PURE] THEN
          FIRST [use_lane 0;use_lane 1];
          ordinary 2;ordinary 3;ordinary 4];
        use_lane 5]);
    DISCH_THEN(fun fields ->
      let unary,binary = CONJ_PAIR fields in
      let use_lane lane =
        ACCEPT_TAC(REWRITE_RULE[SOURCE_MODE_UNARY;SOURCE_CACHED_UNARY_PURE]
          (SPEC lane unary)) in
      REPEAT CONJ_TAC THENL
       [use_lane `SourceMemoCore F`;use_lane `SourceMemoCore T`;
        use_lane `SourceMemoWhnf`;use_lane `SourceMemoInfer`;use_lane `SourceMemoIO`;
        ACCEPT_TAC binary])]);;''',
             b'''   [STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC source_memo_lane_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
      REWRITE_TAC[SOURCE_MODE_UNARY;SOURCE_CACHED_UNARY_PURE] THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]];
    STRIP_TAC THEN REPEAT CONJ_TAC THEN
    ASM_MESON_TAC[SOURCE_MODE_UNARY;SOURCE_CACHED_UNARY_PURE]]);;''', 1),
        ]),
    'Source_cached_inference_operations': (
        '32543f2958927562ccb57ddb87c779b96dab60e1e4761f7e75e63140ea016fea',
        [
            (b'''STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC `middle:kexpr` (cases "kexpr")) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_THROW;SOURCE_CACHED_PURE_RUN;distinctness "sum"]) THEN
    ASM_MESON_TAC[]''',
             b'''MP_TAC(ISPEC `middle:kexpr` (cases "kexpr")) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_THROW;SOURCE_CACHED_PURE_RUN;distinctness "sum"] THEN ASM_MESON_TAC[]''', 1),
        ]),
    'Source_cached_memo_updates': (
        '5f0f24b74840f533d16fab26a211654e64a719dc23d993213952bb72380abaa3',
        [
            (b'''DISCH_THEN(fun evidence ->
    let existing,inserted = CONJ_PAIR evidence in
    let certify prior =
      FIRST [ACCEPT_TAC prior;
             REPEAT GEN_TAC THEN COND_CASES_TAC THEN
             ASM_REWRITE_TAC[injectivity "option"] THEN
             ASM_MESON_TAC[prior;inserted]] in
    REPEAT CONJ_TAC THENL (List.map certify (CONJUNCTS existing))));;''',
             b'''REPEAT STRIP_TAC THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option"]) THEN
  ASM_MESON_TAC[]);;''', 1),
            (b'''DISCH_THEN(fun evidence ->
    let existing,inserted = CONJ_PAIR evidence in
    let certify prior =
      FIRST [ACCEPT_TAC prior;
             REPEAT GEN_TAC THEN COND_CASES_TAC THEN
             ASM_REWRITE_TAC[injectivity "option"] THENL
              [POP_ASSUM(fun th -> MAP_EVERY SUBST1_TAC
                 (CONJUNCTS (REWRITE_RULE[PAIR_EQ] th))) THEN
               DISCH_THEN (SUBST1_TAC o SYM) THEN ACCEPT_TAC inserted;
               MATCH_ACCEPT_TAC prior]] in
    REPEAT CONJ_TAC THENL (List.map certify (CONJUNCTS existing))));;''',
             b'''REPEAT STRIP_TAC THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option"]) THEN
  ASM_MESON_TAC[PAIR_EQ]);;''', 1),
        ]),
    'Source_cached_leaf_refinement': (
        'fe71a3cffcd3dc804e6a9fb73fb8c443fc4e85f59cd1ee5ec79100f8bbc5178c',
        [
            (br''',
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_PROJECTION] THEN
  MP_TAC(ISPEC `getAppFn te` (cases "kexpr")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_THROW;distinctness "sum"] THEN
  (fun ((asl,w)as g)->
   let term=find_term(fun t->try let f,_=strip_comb t in fst(dest_const f)="source_indexedFindProj" with _->false)w in
   STRUCT_CASES_THEN (fun th -> ASSUME_TAC th THEN SUBST1_TAC th) (ISPEC term(cases "option"))g) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_THROW;distinctness "sum";SOURCE_CACHED_BIND_RUN;
   SOURCE_CACHED_REQUIRE_RUN;SOURCE_CACHED_PURE_RUN] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_THROW;distinctness "sum";
   SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_REQUIRE_RUN;SOURCE_CACHED_PURE_RUN] THEN ASM_MESON_TAC[]);;''',
             br''',
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_PROJECTION] THEN
  MP_TAC(ISPEC `getAppFn te` (cases "kexpr")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_THROW;distinctness "sum"] THEN
  (fun ((asl,w)as g)->
   let term=find_term(fun t->try let f,_=strip_comb t in fst(dest_const f)="source_indexedFindProj" with _->false)w in
   STRUCT_CASES_TAC(ISPEC term(cases "option"))g) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_THROW;distinctness "sum";SOURCE_CACHED_BIND_RUN;
   SOURCE_CACHED_REQUIRE_RUN;SOURCE_CACHED_PURE_RUN] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_THROW;distinctness "sum";
   SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_REQUIRE_RUN;SOURCE_CACHED_PURE_RUN] THEN MESON_TAC[]);;''', 1),
            (br''',
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`fe:source_indexed_env`;`sn:kname`;`i:num`;`pe:kexpr`;`te:kexpr`;
    `st:source_cached_state`;`value:kexpr`;`next:source_cached_state`] SOURCE_CACHED_PROJECTION_RUN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_THEN `cn:kname=sn` SUBST_ALL_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INFER_PROJECTION;SOURCE_GUARD;SOURCE_BIND_INR]);;''',
             br''',
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`fe:source_indexed_env`;`sn:kname`;`i:num`;`pe:kexpr`;`te:kexpr`;
    `st:source_cached_state`;`value:kexpr`;`next:source_cached_state`] SOURCE_CACHED_PROJECTION_RUN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INFER_PROJECTION;SOURCE_GUARD;SOURCE_BIND_INR]);;''', 1),
            (br''',
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_cachedUnfoldDefinition fe e st=INR(value,next)` THEN
  REWRITE_TAC[SOURCE_CACHED_UNFOLD_DEFINITION;SOURCE_UNFOLD_DEFINITION;SOURCE_UNFOLD_HEAD] THEN
  MP_TAC(ISPEC `getAppFn e`(cases "kexpr")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_UNFOLD_HEAD] THEN
  TRY(STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  (fun ((asl,w)as g)->
   let term=find_term(fun t->try let f,_=strip_comb t in fst(dest_const f)="Env_find" with _->false)w in
   STRUCT_CASES_THEN (fun th -> ASSUME_TAC th THEN SUBST1_TAC th) (ISPEC term(cases "option"))g) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_UNFOLD_FOUND] THEN
  TRY(STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  (fun ((asl,w)as g)->
   let ci=find_term(fun t->is_var t && type_of t=`:constant_info`)w in
   STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC ci(cases "constant_info"))g) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_UNFOLD_INFO] THEN
  TRY(STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_CACHED_BIND_RUN] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun read -> MP_TAC(MATCH_MP SOURCE_CACHED_VALUE_AT_CORRECT
    (CONJ (ASSUME `source_cachedOK mode env st`)
      (CONJ (ASSUME `!name. source_indexedFind fe name=Env_find env name`) read)))) THEN
  ASM_REWRITE_TAC[injectivity "option";injectivity "constant_info"] THEN
  MESON_TAC[]);;''',
             br''',
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_cachedUnfoldDefinition fe e st=INR(value,next)` THEN
  REWRITE_TAC[SOURCE_CACHED_UNFOLD_DEFINITION;SOURCE_UNFOLD_DEFINITION;SOURCE_UNFOLD_HEAD] THEN
  MP_TAC(ISPEC `getAppFn e`(cases "kexpr")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_UNFOLD_HEAD] THEN
  TRY(STRIP_TAC THEN ASM_REWRITE_TAC[]) THEN
  (fun ((asl,w)as g)->
   let term=find_term(fun t->try let f,_=strip_comb t in fst(dest_const f)="source_indexedFind" with _->false)w in
   STRUCT_CASES_TAC(ISPEC term(cases "option"))g) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_UNFOLD_FOUND] THEN
  TRY(STRIP_TAC THEN ASM_REWRITE_TAC[]) THEN
  (fun ((asl,w)as g)->
   let ci=find_term(fun t->is_var t && type_of t=`:constant_info`)w in
   STRUCT_CASES_TAC(ISPEC ci(cases "constant_info"))g) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_UNFOLD_INFO] THEN
  TRY(STRIP_TAC THEN ASM_REWRITE_TAC[]) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_CACHED_BIND_RUN] THEN
  REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_CACHED_VALUE_AT_CORRECT;injectivity "option";injectivity "constant_info"]);;''', 1),
        ]),
    'Source_cached_spine_simulation': (
        'ab71d62db4bdb63b61336ab2e816201d8cf07220af5c8f00c13befdb993f69fe',
        [
            (br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
    `source_gradeCalls full mode`;`d:num`;`e:kexpr`] SOURCE_CACHED_INFER_CALL_SIM) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_RESULT_SIM] THEN
  DISCH_THEN(MP_TAC o SPECL [`st:source_cached_state`;`value:kexpr`;
    `next:source_cached_state`]) THEN ASM_REWRITE_TAC[]);;''',
             br'''  MESON_TAC[SOURCE_CACHED_INFER_CALL_SIM;SOURCE_CACHED_RESULT_SIM]);;''', 1),
            (br'''  REPEAT GEN_TAC THEN BOOL_CASES_TAC `full:bool` THEN
  REWRITE_TAC[SOURCE_CACHED_SPINE_ARGUMENT] THENL
   [ALL_TAC;
    REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_SPINE_ARGUMENT_CHECK;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[]] THEN
  REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_REQUIRE_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?argty inferst. source_cachedCallInfer r d a st=INR(argty,inferst) /\
    source_cachedDefeqArg r d a argty dom inferst=INR(T,next)`
    (X_CHOOSE_THEN `argty:kexpr`(X_CHOOSE_THEN `inferst:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(ISPECL [`T`;`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;
    `a:kexpr`;`st:source_cached_state`;`argty:kexpr`;`inferst:source_cached_state`]
    SOURCE_CACHED_GRADE_INFER_RUN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`source_gradeCalls T mode`;
    `d:num`;`a:kexpr`;`argty:kexpr`;`dom:kexpr`] SOURCE_CACHED_DEFEQ_ARG_SIM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CACHED_RESULT_SIM] THEN
  DISCH_THEN(MP_TAC o ISPECL [`inferst:source_cached_state`;`T`;`next:source_cached_state`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC[];ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\fuel.source_call_infer(source_gradeCalls T mode fuel)env d a`;
    `\fuel.source_defeqArg(source_gradeCalls T mode fuel)env d a argty dom`;
    `argty:kexpr`;`T`]SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_GRADE_INFER_FUEL_MONOTONE] THEN REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
    MESON_TAC[SOURCE_DEFEQ_ARG_REFINES;SOURCE_GRADE_CALLS_REFINES;SOURCE_RESULT_REFINES];
    DISCH_THEN(X_CHOOSE_THEN `fuel:num` (STRIP_ASSUME_TAC o REWRITE_RULE[])) THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_SPINE_ARGUMENT_CHECK;SOURCE_BIND_INR;SOURCE_GUARD]]);;''',
             br'''  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_SPINE_ARGUMENT] THEN COND_CASES_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_SPINE_ARGUMENT_CHECK;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[]] THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_REQUIRE_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ta interim. source_cachedCallInfer r d a st=INR(ta,interim) /\
    source_cachedDefeqArg r d a ta dom interim=INR(T,next)`
    (X_CHOOSE_THEN `ta:kexpr`(X_CHOOSE_THEN `interim:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env interim /\ source_frame d ta /\
    source_fuelRuns(\fuel.source_call_infer(source_gradeCalls full mode fuel)env d a)ta`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_GRADE_INFER_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
    source_fuelRuns(\fuel.source_defeqArg(source_gradeCalls full mode fuel)env d a ta dom)T`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_ARG_SIM;SOURCE_CACHED_RESULT_SIM];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`\fuel.source_call_infer(source_gradeCalls full mode fuel)env d a`;
    `\fuel.source_defeqArg(source_gradeCalls full mode fuel)env d a ta dom`;
    `ta:kexpr`;`T`]SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_GRADE_INFER_FUEL_MONOTONE;SOURCE_FUEL_MONOTONE] THEN
    MESON_TAC[SOURCE_DEFEQ_ARG_REFINES;SOURCE_GRADE_CALLS_REFINES;SOURCE_RESULT_REFINES];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_SPINE_ARGUMENT_CHECK;SOURCE_BIND_SUCCESS] THEN
    ASM_MESON_TAC[SOURCE_GUARD]]);;''', 1),
            (br'''  DISCH_THEN(X_CHOOSE_THEN `fuel:num` (STRIP_ASSUME_TAC o REWRITE_RULE[])) THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
  ASM_REWRITE_TAC[SOURCE_BULK_SPINE;GSYM SOURCE_SPINE_ARGUMENT_CHECK;SOURCE_BIND_INR]);;''',
             br'''  REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_BULK_SPINE;GSYM SOURCE_SPINE_ARGUMENT_CHECK;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]);;''', 1),
            (br'''  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "non_pi") STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`\fuel.source_call_whnf(source_gradeCalls full mode fuel)env d(source_instantiateList acc ty 0)`;
    `\fuel.source_spineArgumentCheck full(source_gradeCalls full mode fuel)env d a dom`;
    `\fuel.source_bulkSpine full args(source_gradeCalls full mode fuel)env d body[a]`;
    `EForall dom body`;`T`;`value:kexpr`]SOURCE_FUEL_RUNS_THREE) THEN
  ASM_REWRITE_TAC[SOURCE_GRADE_WHNF_FUEL_MONOTONE;SOURCE_SPINE_ARGUMENT_FUEL_MONOTONE;
   SOURCE_GRADE_SPINE_FUEL_MONOTONE] THEN
  DISCH_THEN(X_CHOOSE_THEN `fuel:num` (STRIP_ASSUME_TAC o REWRITE_RULE[])) THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
  STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC `ty:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_BULK_SPINE;GSYM SOURCE_SPINE_ARGUMENT_CHECK;SOURCE_BIND_INR] THEN
  REMOVE_THEN "non_pi" MP_TAC THEN REWRITE_TAC[injectivity "kexpr"] THEN MESON_TAC[]);;''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\fuel.source_call_whnf(source_gradeCalls full mode fuel)env d(source_instantiateList acc ty 0)`;
    `\fuel.source_spineArgumentCheck full(source_gradeCalls full mode fuel)env d a dom`;
    `\fuel.source_bulkSpine full args(source_gradeCalls full mode fuel)env d body[a]`;
    `EForall dom body`;`T`;`value:kexpr`]SOURCE_FUEL_RUNS_THREE) THEN
  ASM_REWRITE_TAC[SOURCE_GRADE_WHNF_FUEL_MONOTONE;SOURCE_SPINE_ARGUMENT_FUEL_MONOTONE;
   SOURCE_GRADE_SPINE_FUEL_MONOTONE] THEN DISCH_THEN(X_CHOOSE_THEN `fuel:num` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
  STRUCT_CASES_TAC(ISPEC `ty:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_BULK_SPINE;SOURCE_BIND_INR;GSYM SOURCE_SPINE_ARGUMENT_CHECK] THEN
  ASM_MESON_TAC[]);;''', 1),
            (br'''  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_CACHED_SPINE_EMPTY;injectivity "sum";PAIR_EQ;SOURCE_BULK_SPINE;
     SOURCE_FUEL_RUNS_PURE;ALL] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`a:kexpr`;`args:kexpr list`] THEN DISCH_THEN(LABEL_TAC "tail")] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SOURCE_CACHED_SPINE_TRACE) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `dom:kexpr` (X_CHOOSE_THEN `body:kexpr`
      (X_CHOOSE_THEN `checked:source_cached_state` (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))))
    (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `dom:kexpr` (X_CHOOSE_THEN `body:kexpr`
        (X_CHOOSE_THEN `normalized:source_cached_state`
          (X_CHOOSE_THEN `checked:source_cached_state` STRIP_ASSUME_TAC)))))) THENL
   [MP_TAC(SPECL [`d:num`;`acc:kexpr list`;`dom:kexpr`;`body:kexpr`;`a:kexpr`]
      SOURCE_BULK_PI_ARGUMENT_FRAME) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN STRIP_ASSUME_TAC] THEN
    MP_TAC(SPECL [`full:bool`;`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
      `d:num`;`a:kexpr`;`source_instantiateList(REVERSE acc)dom 0`;
      `st:source_cached_state`;`T`;`checked:source_cached_state`] SOURCE_CACHED_SPINE_ARGUMENT_RUN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "tail" (MP_TAC o SPECL
     [`full:bool`;`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;
      `body:kexpr`;`APPEND acc[a:kexpr]`;`checked:source_cached_state`;`value:kexpr`;
      `next:source_cached_state`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[REVERSE_APPEND;REVERSE;APPEND])] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_GRADE_SPINE_PI_JOIN THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`full:bool`;`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
      `d:num`;`source_instantiateList(REVERSE acc)ty 0`;`st:source_cached_state`;
      `EForall dom body`;`normalized:source_cached_state`] SOURCE_CACHED_GRADE_WHNF_RUN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[SOURCE_FRAME_PI_PARTS])] THEN
    MP_TAC(SPECL [`full:bool`;`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
      `d:num`;`a:kexpr`;`dom:kexpr`;`normalized:source_cached_state`;`T`;`checked:source_cached_state`]
      SOURCE_CACHED_SPINE_ARGUMENT_RUN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `source_frame d(source_inst1 a 0 body)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    REMOVE_THEN "tail" (MP_TAC o SPECL
     [`full:bool`;`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;
      `body:kexpr`;`[a:kexpr]`;`checked:source_cached_state`;`value:kexpr`;`next:source_cached_state`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REVERSE;APPEND;SOURCE_INSTANTIATE_LIST_SINGLE];
      DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[REVERSE;APPEND])] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SPECL [`full:bool`;`mode:source_mode`;`env:kenv`;`args:kexpr list`;`d:num`;
      `ty:kexpr`;`dom:kexpr`;`body:kexpr`;`REVERSE(acc:kexpr list)`;`a:kexpr`;`value:kexpr`]
      SOURCE_GRADE_SPINE_NORMALIZED_JOIN) THEN ASM_REWRITE_TAC[]]);;''',
             br'''  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CACHED_SPINE_EMPTY;injectivity "sum";PAIR_EQ;SOURCE_BULK_SPINE;
     SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SOURCE_CACHED_SPINE_TRACE) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_SPINE_ARGUMENT_RUN;SOURCE_BULK_PI_ARGUMENT_FRAME;
     SOURCE_GRADE_SPINE_PI_JOIN;REVERSE_APPEND;REVERSE;APPEND];
    ASM_MESON_TAC[SOURCE_CACHED_GRADE_WHNF_RUN;SOURCE_CACHED_SPINE_ARGUMENT_RUN;
     SOURCE_FRAME_PI_PARTS;SOURCE_FRAME_INSTANTIATE;SOURCE_INSTANTIATE_LIST_SINGLE;
     SOURCE_GRADE_SPINE_NORMALIZED_JOIN;REVERSE;APPEND]]);;''', 1),
            (br'''  MP_TAC(SPECL [`getAppArgs e`;`d:num`;`getAppFn e`] SOURCE_FRAME_MKAPPN) THEN
  ASM_REWRITE_TAC[MKAPPN_GETAPP] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`full:bool`;`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;
    `getAppFn e`;`st:source_cached_state`;`middle:kexpr`;`interim:source_cached_state`]
    SOURCE_CACHED_GRADE_INFER_RUN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN STRIP_ASSUME_TAC] THEN
  MP_TAC(SPECL [`getAppArgs e`;`full:bool`;`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
    `d:num`;`middle:kexpr`;`[]:kexpr list`;`interim:source_cached_state`;`value:kexpr`;
    `next:source_cached_state`] SOURCE_CACHED_SPINE_FROM_RECURSIVE_CALLS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REVERSE;SOURCE_INSTANTIATE_LIST_NIL];
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[REVERSE])] THEN
  MP_TAC(SPECL [`getAppArgs e`;`full:bool`;`mode:source_mode`;`env:kenv`;`d:num`;
    `getAppFn e`;`middle:kexpr`;`[]:kexpr list`;`value:kexpr`]
    SOURCE_BULK_SPINE_ORIGINAL_CHAINED_RUN) THEN
  ASM_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_NIL;MKAPPN_GETAPP]);;''',
             br'''  SUBGOAL_THEN `source_frame d(getAppFn e) /\ ALL(source_frame d)(getAppArgs e)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env interim /\ source_frame d middle /\
    source_fuelRuns(\fuel.source_call_infer(source_gradeCalls full mode fuel)env d(getAppFn e))middle`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_GRADE_INFER_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ source_frame d value /\
    source_fuelRuns(\fuel.source_bulkSpine full(getAppArgs e)(source_gradeCalls full mode fuel)env d middle [])value`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_SPINE_FROM_RECURSIVE_CALLS;REVERSE;SOURCE_INSTANTIATE_LIST_NIL];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_BULK_SPINE_ORIGINAL_CHAINED_RUN;SOURCE_INSTANTIATE_LIST_NIL;MKAPPN_GETAPP]);;''', 1),
            (br'''    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
       `source_pureKnot mode`] SOURCE_CACHED_CALLS_SIM_IO) THEN
      ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(ISPECL [`F`;`mode:source_mode`;`env:kenv`;`source_cachedIOView r`;`d:num`;`EApp f a`;
    `st:source_cached_state`;`value:kexpr`;`next:source_cached_state`]
    SOURCE_CACHED_APPLICATION_ORIGINAL_RUN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[]];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_IO_VIEW_INFER] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_TAC `fuel:num`))) THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `fuel:num`num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_PURE_KNOT;SOURCE_CORE_KNOT;SOURCE_CALL_INFERIO;
     SOURCE_FAIL;distinctness "sum"]) THEN FIRST_ASSUM CONTR_TAC;''',
             br'''    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_CALLS_SIM_IO];ALL_TAC] THEN
  MP_TAC(ISPECL [`F`;`mode:source_mode`;`env:kenv`;`source_cachedIOView r`;`d:num`;`EApp f a`;
    `st:source_cached_state`;`value:kexpr`;`next:source_cached_state`]
    SOURCE_CACHED_APPLICATION_ORIGINAL_RUN) THEN ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_IO_VIEW_INFER] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_TAC `fuel:num`))) THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `fuel:num`num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_PURE_KNOT;SOURCE_CORE_KNOT;SOURCE_CALL_INFERIO;
     SOURCE_FAIL;distinctness "sum"]) THEN ASM_REWRITE_TAC[];''', 1),
            (br''',
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ty:kexpr`(cases "kexpr")) THEN
  BOOL_CASES_TAC `full:bool` THEN
  REWRITE_TAC[SOURCE_CACHED_INFER_SPINE;SOURCE_CACHED_SPINE_ARGUMENT;SOURCE_CACHED_BIND_RUN;
    SOURCE_CACHED_INST_REV_RUN;SOURCE_CACHED_REQUIRE_RUN;SOURCE_CACHED_PURE_RUN;
    distinctness "kexpr";injectivity "kexpr"] THEN
  REPEAT STRIP_TAC THEN
  TRY(source_cached_bulk_step_match_tac THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_THROW;distinctness "sum";SOURCE_CACHED_BIND_RUN;
      SOURCE_CACHED_REQUIRE_RUN;SOURCE_CACHED_PURE_RUN])) THEN
  ASM_MESON_TAC[]);;''',
             br''',
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ty:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_CACHED_INFER_SPINE;SOURCE_CACHED_INST_REV;SOURCE_CACHED_BIND;
    SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND;distinctness "kexpr";injectivity "kexpr"] THEN
  REWRITE_TAC[GSYM SOURCE_CACHED_BIND;GSYM SOURCE_CACHED_SPINE_ARGUMENT;SOURCE_CACHED_BIND_RUN] THEN
  REPEAT STRIP_TAC THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_SPINE_ARGUMENT;SOURCE_CACHED_BIND_RUN;
    SOURCE_CACHED_REQUIRE_RUN;SOURCE_CACHED_PURE_RUN]) THEN
  source_cached_bulk_step_match_tac THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_THROW;distinctness "sum";SOURCE_CACHED_BIND_RUN]) THEN
  ASM_MESON_TAC[SOURCE_CACHED_SPINE_ARGUMENT;SOURCE_CACHED_BIND_RUN;
    SOURCE_CACHED_REQUIRE_RUN;SOURCE_CACHED_PURE_RUN]);;''', 1),
        ]),
    'Source_refinement_equality': (
        'f607946bf6fbae9200bf43facf14c6797045ee72001039f8c6c011decf3e714e',
        [
            (br'''  REPEAT GEN_TAC THEN DISCH_TAC THEN
  STRUCT_CASES_TAC(ISPEC `a:kexpr`(cases "kexpr")) THEN
  STRUCT_CASES_TAC(ISPEC `b:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_DEFEQ_STUCK;LET_DEF;LET_END_DEF] THEN
  (* Only string literals and applications of nullary constants need
     nested patterns. Never split an arbitrary application argument. *)
  REPEAT((fun ((_,w) as g) ->
    let tm=find_term(fun t -> let h,args=strip_comb t in
      is_const h && fst(dest_const h)="_MATCH" && length args=2)w in
    let subject=hd(snd(strip_comb tm)) in
    let vars=frees subject in
    let v,ct=
      try find(fun v -> type_of v=`:kliteral`)vars,cases "kliteral" with Failure _ ->
      try find(fun v -> type_of v=`:klevel list`)vars,list_CASES with Failure _ ->
      let app=find_term(fun t -> let h,args=strip_comb t in
        is_const h && fst(dest_const h)="EApp" && length args=2 && is_var(hd args))subject in
      hd(snd(strip_comb app)),cases "kexpr" in
    STRUCT_CASES_TAC(ISPEC v ct)g) THEN ASM_REWRITE_TAC[]) THEN''',
             br'''  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_STUCK;LET_DEF;LET_END_DEF] THEN''', 1),
        ]),
    'Source_spine_chained_inference': (
        '89da68d733d0407e856855af29eed7c1957fe7d33a10832a4e9753d464d75369',
        [
            (br'''    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[SOURCE_FUEL_RUNS]) THEN
    DISCH_THEN(X_CHOOSE_THEN `fuel:num`
      (MP_TAC o MATCH_MP SOURCE_BULK_SPINE_UNCONS)) THEN
    DISCH_THEN(X_CHOOSE_THEN `nextTy:kexpr`
      (X_CHOOSE_THEN `nextAcc:kexpr list`
        (X_CHOOSE_THEN `middle:kexpr`
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))))) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`nextTy:kexpr`;`nextAcc:kexpr list`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_CHAINED_APPLICATION_RUN THEN
      EXISTS_TAC `source_instantiateList acc ty 0` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
      FIRST_ASSUM ACCEPT_TAC]]);;''',
             br'''    ASM_MESON_TAC[SOURCE_BULK_SPINE_UNCONS;SOURCE_CHAINED_APPLICATION_RUN;SOURCE_FUEL_RUNS]]);;''', 1),
            (br'''  DISCH_THEN(X_CHOOSE_THEN `fuel:num` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
  ASM_REWRITE_TAC[SOURCE_CHAINED_INFER_STEP;SOURCE_BIND_INR]);;''',
             br'''  REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHAINED_INFER_STEP;SOURCE_BIND_SUCCESS] THEN
  MESON_TAC[SOURCE_BIND_INR]);;''', 1),
            (br'''  TRY((fun ((asl,w)as g)->
   let pred t=try let f,args=strip_comb t in fst(dest_const f)="_MATCH" && length args=2 with _->false in
   let th=find(fun th->can(find_term pred)(concl th))(map snd asl) in
   let scrutinee=hd(snd(strip_comb(find_term pred(concl th)))) in
   STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC scrutinee(cases "kexpr"))g) THEN
   RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS]) THEN
   REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC))) THEN
  TRY(FIRST_ASSUM CONTR_TAC) THEN
  (fun ((asl,w)as g)->
   let rest th=let head,args=strip_comb(lhs(concl th)) in
     if fst(dest_const head)="source_bulkSpine" && length args=7
     then List.nth args 5,List.nth args 6 else failwith "spine tail" in
   let ty,vs=tryfind rest (map snd asl) in
   MAP_EVERY EXISTS_TAC [ty;vs;list_mk_comb(`source_instantiateList`,[vs;ty;`0`])]g) THEN
  ASM_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_PI;SOURCE_INSTANTIATE_LIST_SINGLE;
    SOURCE_INSTANTIATE_LIST_CONS] THEN
  MATCH_MP_TAC SOURCE_CHAINED_STEP_FROM_PARTS THEN
  FIRST_ASSUM(fun th ->
    let unit = MATCH_MP SOURCE_SPINE_ARGUMENT_UNIT th in
    EXISTS_TAC (rand(lhs(concl th))) THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN CONJ_TAC THENL
      [FIRST[EXISTS_TAC `fuel:num` THEN FIRST_ASSUM ACCEPT_TAC;
             EXISTS_TAC `2` THEN MATCH_ACCEPT_TAC SOURCE_WHNF_PI_AT_TWO];
       EXISTS_TAC `fuel:num` THEN ACCEPT_TAC (REWRITE_RULE[unit]th)]));;''',
             br'''  TRY
   (SUBGOAL_THEN `!dom body.source_fuelRuns
     (\f.source_call_whnf(source_gradeCalls full mode f)env d(EForall dom body))(EForall dom body)`
     ASSUME_TAC THENL [REWRITE_TAC[SOURCE_FUEL_RUNS] THEN MESON_TAC[SOURCE_WHNF_PI_AT_TWO];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_CHAINED_STEP_FROM_PARTS;SOURCE_SPINE_ARGUMENT_UNIT;
     SOURCE_INSTANTIATE_LIST_PI;SOURCE_INSTANTIATE_LIST_CONS;ONE;SOURCE_FUEL_RUNS]) THEN
  (fun ((asl,w)as g)->
   let pred t=try let f,args=strip_comb t in fst(dest_const f)="_MATCH" && length args=2 with _->false in
   let th=find(fun th->can(find_term pred)(concl th))(map snd asl) in
   let scrutinee=hd(snd(strip_comb(find_term pred(concl th)))) in
   STRUCT_CASES_TAC(ISPEC scrutinee(cases "kexpr"))g) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS]) THEN
  ASM_MESON_TAC[SOURCE_CHAINED_STEP_FROM_PARTS;SOURCE_SPINE_ARGUMENT_UNIT;
   SOURCE_INSTANTIATE_LIST_SINGLE;SOURCE_FUEL_RUNS]);;''', 1),
        ]),
    'Source_indexed_worker_twins': (
        'e23f9fd463fd67bc2afbd95762488cdd01535a9cc0b2b84ed1c3d020708efccf',
        [
            (b"  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `a:num#constant_info` ASSUME_TAC)\n    (ISPEC `source_indexedMap fe n` (cases \"option\")) THEN ASM_REWRITE_TAC[] THEN",
             b"  STRUCT_CASES_TAC(ISPEC `source_indexedMap fe n`(cases \"option\")) THEN ASM_REWRITE_TAC[] THEN", 1),
            (b"  CONJ_TAC THEN GEN_TAC THEN\n  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `a:num#num#num` SUBST1_TAC)\n    (ISPEC `B(n:kname):(num#num#num)option` (cases \"option\")) THEN",
             b"  CONJ_TAC THEN GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `B(n:kname):(num#num#num)option`(cases \"option\")) THEN", 1),
        ]),
    'Source_abstract_range': (
        '95bf65328dd25430d5d7ec2077e9a8d1b2f3cb1d328636b1f33eb8b3bc655489',
        [
            (b'EBVar(c+((d+k)-1-i))', b'EBVar(c+(d+k-1-i))', 1),
            (b'`(d+1)-1-d=0`', b'`d+1-1-d=0`', 1),
        ]),
    'Source_bulk_instantiation': (
        'b0019e161565354ac97eacb792e728c10fd15f2ed85dc8ac511afd32832924ae',
        [
            (br'''FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[RIGHT_IMP_FORALL_THM]) THEN''',
             br'''FIRST_X_ASSUM MATCH_MP_TAC THEN''', 1),
            (b'`(SUC d+j)-d=SUC j`', b'`SUC d+j-d=SUC j`', 2),
            (b'`(SUC d+j)-SUC d=j`', b'`SUC d+j-SUC d=j`', 2),
            (b'`d<(SUC d+j)-LENGTH(vs:kexpr list)`', b'`d<SUC d+j-LENGTH(vs:kexpr list)`', 1),
        ]),
}

IDENT = r"[A-Za-z_][A-Za-z_0-9']*"
LITERAL = re.compile(r'\(\*.*?\*\)|"(?:\\.|[^"\\])*"|\x60[^\x60]*\x60', re.S)
BINDING = re.compile(r'^(?:let|and)\s+(?:rec\s+)?\(?\s*(' + IDENT +
                     r'(?:\s*,\s*' + IDENT + r')*)', re.M)
QUOTED = re.compile(r'^let\s+(' + IDENT + r')\s*=\s*'
                    r'(prove\s*\(|new_definition\b|new_recursive_definition\s+' +
                    IDENT + r')\s*\x60([^\x60]+)\x60', re.M)
DATATYPE = re.compile(r'^let\s+(' + IDENT + r')\s*,\s*(' + IDENT +
                      r')\s*=\s*define_type\s*"([^"\\]+)"\s*;;', re.M)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def local(path):
    # Retain the old absolute spelling in the plan, never read the old host.
    relative = path.split('/port/')[-1]
    require(relative.startswith(('hol-light/', 'verification/logs/')) and
            '..' not in Path(relative).parts, 'unrecognized source path ' + path)
    return ROOT / relative


def read(path, digest, inputs):
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == digest, f'changed source input {path}')
    require(inputs.setdefault(str(path), digest) == digest, f'conflicting pin {path}')
    return data


def catalogs(plan, inputs):
    """Use the pinned provider order plus its addenda and the knot source pins."""
    providers = {}
    for pin in plan['source_provider_catalog_pins']:
        catalog = json.loads(read(local(pin['path']), pin['sha256'], inputs))
        key = ('ordered_source_providers' if 'ordered_source_providers' in catalog
               else 'ordered_additional_providers')
        for entry in catalog[key]:
            unit = entry['module']
            require(unit not in providers, 'ambiguous provider ' + unit)
            providers[unit] = (local(entry['path']), entry['sha256'], entry['opens'])
    for row in plan['ordered_units']:
        unit = row['unit']
        pin = (local(row['host_source']), row['host_source_sha256'],
               row['dependencies']['current_source_open_order'])
        require(providers.setdefault(unit, pin) == pin, 'conflicting source or opens ' + unit)
    return providers


def source_text(data, unit):
    # Keep quotations byte-exact. Mask ML comments and both kinds of literal
    # when identifying ML dependencies. Unsupported layouts must be reviewed.
    text = data.decode('utf-8')
    plain = LITERAL.sub(' ', text)
    require(not any(k in plain for k in ('(*', '*)', '"', '\x60')),
            'unrecognized comment or quotation in ' + unit)
    clean = LITERAL.sub(lambda m: ' ' if m[0].startswith('(*') else m[0], text)
    return clean, plain


def ml_names(plain):
    return Counter(name for group in BINDING.findall(plain)
                   for name in re.split(r'\s*,\s*', group))


def datatype(unit, induct, recursion, quote):
    name, sep, rhs = quote.partition('=')
    name = name.strip()
    require(sep and re.fullmatch(IDENT, name) and induct == name + '_INDUCT'
            and recursion == name + '_RECURSION', 'unexpected type binding in ' + unit)
    constructors = []
    for tag, part in enumerate(rhs.split('|')):
        # Only simple nonrecursive sums / products. Preserve field types, including
        # parentheses around function and product types, for the registration audit.
        parts = []
        depth = 0
        start = 0
        for i, ch in enumerate(part + ' '):
            depth += (ch == '(') - (ch == ')')
            require(depth >= 0, 'unbalanced type ' + name)
            if ch.isspace() and depth == 0:
                if i > start:
                    parts.append(part[start:i])
                start = i + 1
        require(depth == 0 and parts and re.fullmatch(r'[A-Z]\w*', parts[0])
                and not re.search(r'\b' + re.escape(name) + r'\b', part)
                and all(re.fullmatch(r'\w+|\([\w#()\s>\-+]+\)', s) for s in parts[1:]),
                'unsupported constructor in ' + name)
        constructors.append({'name': parts[0], 'tag': tag, 'arity': len(parts) - 1,
                             'fields': parts[1:]})
    return {'unit': unit, 'name': name, 'arity': 0, 'quotation': quote,
            'quotation_sha256': hashlib.sha256(quote.encode()).hexdigest(),
            'constructors': constructors, 'witnesses': [unit + '.' + x for x in (induct, recursion)]}


def bindings(row, source, plain):
    unit = row['unit']
    arrays = row['export_arrays']
    names = ml_names(plain)
    require(arrays and row['standard_export_array_found'] and
            {n for n in names if n.endswith('_theorems')} == {a['array'] for a in arrays},
            'missing or unrecorded export array ' + unit)
    require(all(count == 1 for count in names.values()), 'shadowed ML binding ' + unit)
    exported = {}
    for array in arrays:
        name = array['array']
        matches = re.findall(r'^let\s+' + re.escape(name) + r'\s*=\s*\[([^\]]+)\]\s*;;',
                             source, re.M)
        require(len(matches) == 1 and array['textual_name_value_identity'],
                'unknown export layout ' + unit)
        entries = matches[0].strip().removesuffix(';').split(';')
        named = array['named_exports']
        require(len(entries) == len(named) > 0, 'incomplete export array ' + unit)
        for text, n in zip(entries, named, strict=True):
            match = re.fullmatch(r'\s*"(' + IDENT + r')"\s*,\s*\1\s*', text)
            require(n not in exported and match and match[1] == n,
                    'wrong name/value pair ' + unit + '.' + n)
            exported[n] = name

    proofs, declarations, types = {}, [], []
    operations = Counter()
    for n, form, quote in QUOTED.findall(source):
        op = re.match(IDENT, form)[0]
        operations[op] += 1
        item = {'unit': unit, 'name': unit + '.' + n, 'local_name': n,
                'quotation': quote, 'quotation_sha256': hashlib.sha256(quote.encode()).hexdigest()}
        if op == 'prove':
            require(n in exported and n not in proofs, 'unaccounted proof ' + item['name'])
            proofs[n] = dict(item, export_array=exported[n])
        else:
            head = re.match(r'\s*\(?\s*(?:![^.]+\.\s*)*(source_\w+)\b', quote)
            require(head, 'unsupported defining equation ' + item['name'])
            declarations.append(dict(item, kind=op, head=head[1]))
    for induct, recursion, quote in DATATYPE.findall(source):
        types.append(datatype(unit, induct, recursion, quote))
        operations['define_type'] += 1
    observed = Counter(re.findall(r'\b(?:prove|define|define_type|new_\w+|mk_thm)\b', plain))
    require(observed == operations and proofs.keys() == exported.keys(),
            f'unaccounted proof or registration in {unit}: {observed - operations}')
    return [proofs[n] for n in exported], declarations, types


def visibility(row, plain, names):
    unit = row['unit']
    deps = row['dependencies']
    implicit = deps['compiler_implicit_opens']
    recorded = deps['additional_recorded_compile_opens']
    visible = set(implicit + recorded + deps['current_source_open_order'] + [unit])
    edges = set(deps['required_initializers'] + deps['relocation_get_compunits'])
    symbols = set(re.findall(r"(?<![\w'.])" + IDENT, plain))
    evidence = []
    for symbol in sorted(symbols):
        providers = [u for u in names if symbol in names[u]]
        if not providers and not symbol.startswith(('SOURCE_', 'source_')):
            continue  # Non-project HOL / OCaml names are resolved by the compiler.
        accessible = visible.intersection(providers)
        require(len(accessible) <= 1, f'ambiguous visible binding {unit}.{symbol}')
        if not accessible:
            candidates = edges.intersection(providers)
            require(len(candidates) == 1, f'no unique recorded provider for {unit}.{symbol}')
            evidence.append({'binding': symbol, 'provider': next(iter(candidates))})
    opens = list(dict.fromkeys(recorded + [item['provider'] for item in evidence]))
    for symbol in symbols:
        matches = [u for u in visible.union(opens) if symbol in names.get(u, ())]
        require(len(matches) <= 1, f'conflicting candidate opens for {unit}.{symbol}')
    return {'candidate_additional_opens': opens, 'bindings': evidence, 'unresolved': [],
            'recorded_compile_opens': recorded,
            'status': 'source visibility candidates pending compilation'}


def select(first, last, available, inputs=None, *, segment=None):
    """Build a source plan for inclusive 1-based rows after a verified registry.

    The caller supplies the actual prior unit names. Supplying an inputs mapping
    records all selector, catalog, source, and provider digests for the runner.
    """
    pins = {}
    path = Path(__file__).resolve()
    pins[str(path)] = hashlib.sha256(path.read_bytes()).hexdigest()
    if segment is not None:
        helper = Path(segment.__file__).resolve()
        pins[str(helper)] = hashlib.sha256(helper.read_bytes()).hexdigest()
    plan = json.loads(read(PLAN, PLAN_SHA256, pins))
    rows = plan['ordered_units']
    order = [r['unit'] for r in rows]
    require(order == plan['closure']['topological_order'] and len(order) == len(set(order))
            and [r['order'] for r in rows] == list(range(1, len(rows) + 1)),
            'inconsistent knot order')
    require(65 <= first <= last <= len(order), 'invalid or already covered row range')
    available = list(available)
    known = set(available)
    require(len(known) == len(available), 'duplicate prior unit')
    require(set(order[:first - 1]) <= known and not set(order[first - 1:]) & known,
            'registry is not the exact preceding knot prefix')
    providers = catalogs(plan, pins)
    cached = {}

    def get(unit):
        if unit not in cached:
            require(unit in providers, 'no pinned source provider ' + unit)
            source, digest, opens = providers[unit]
            current, edits = SOURCE_EDITS.get(unit, (digest, []))
            data = original = read(source, current, pins)
            for revised, old, count in edits:
                require(original.count(revised) == count, 'wrong inverse edit count ' + unit)
                original = original.replace(revised, old)
            require(hashlib.sha256(original).hexdigest() == digest, 'wrong historical source ' + unit)
            clean, plain = source_text(data, unit)
            require(re.findall(r'^open\s+(\w+)\s*;;', plain, re.M) == opens,
                    'recorded open order differs ' + unit)
            cached[unit] = clean, plain, ml_names(plain)
        return cached[unit]

    ordered, candidates, exports, declarations, types = [], {}, [], [], []
    abbreviations = []
    for row in rows[first - 1:last]:
        unit = row['unit']
        deps = row['dependencies']
        spec = row['compiler_command_spec']
        required = row['dependency_units']
        require(set(required) == {u for group in deps.values() for u in group}
                and required == spec['dependency_interface_units']
                and deps['additional_recorded_compile_opens'] == spec['additional_opens']
                and deps['compiler_implicit_opens'] == plan['compile_template']['known_compiler_opens']
                and spec['source_copy_basename'] == unit.lower() + '.ml',
                'inconsistent compiler dependencies ' + unit)
        missing = set(required) - known
        require(not missing, f'missing prerequisite for {unit}: {sorted(missing)}')
        names = {u: get(u)[2] for u in required if u != 'Hol_fast' and not u.startswith('Stdlib')}
        source, plain, local_names = get(unit)
        names[unit] = local_names
        require(len(re.findall(r'\bopen\b', plain)) == len(deps['current_source_open_order']),
                'unrecorded open in ' + unit)
        if segment is None:
            candidates[unit] = visibility(row, plain, names)
            exp, dec, ty = bindings(row, source, plain)
        else:
            candidates[unit] = segment.visibility(row, plain, names, get)
            exp, dec, ty = segment.bindings(row, source, plain)
            if unit == segment.PIN_UNIT:
                require(row['order'] == 167, 'unexpected pin unit position')
                abbreviations.append(segment.abbreviation(source))
        exports.extend(exp)
        declarations.extend(dec)
        types.extend(ty)
        ordered.append({'order': row['order'], 'unit': unit,
                        'source': {'path': row['host_source'],
                                   'sha256': pins[str(local(row['host_source']))],
                                   'historical_sha256': row['host_source_sha256']},
                        'dependencies': deps, 'dependency_units': required,
                        'original_export_arrays': row['export_arrays'],
                        'expected_exports': [r['name'] for r in exp],
                        'declaration_bindings': [r['name'] for r in dec],
                        'type_bindings': [r['name'] for r in ty]})
        known.add(unit)
    witnesses = [n for ty in types for n in ty['witnesses']]
    theorem_names = [r['name'] for r in exports + declarations] + witnesses
    constants = [r['head'] for r in declarations] + [
        c['name'] for ty in types for c in ty['constructors']]
    for names in (theorem_names, constants, [r['name'] for r in types]):
        require(len(set(names)) == len(names), 'repeated binding in selected rows')
    if inputs is not None:
        require(all(inputs.get(p, h) == h for p, h in pins.items()), 'conflicting runner input')
        inputs.update(pins)
    return {**({'expected_abbreviations': abbreviations} if segment is not None else {}),
            'first': first, 'last': last, 'ordered_sources': ordered,
            'expected_exact_exports': exports, 'expected_exact_declaration_bindings': declarations,
            'expected_type_bindings': types, 'expected_type_witnesses': witnesses,
            'interface_plan': {'source_visibility_candidates': candidates},
            'inputs': pins, 'proof_acceptance': False, 'full_port_complete': False}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('result', type=Path, help='prior Linux replay result (registry for planning only)')
    parser.add_argument('first', type=int)
    parser.add_argument('last', type=int)
    parser.add_argument('--json', action='store_true', help='print complete source selection')
    args = parser.parse_args()
    previous = json.loads(args.result.read_bytes())
    block = select(args.first, args.last, previous['baseline_units'] + previous['loaded_units'])
    if args.json:
        print(json.dumps(block, indent=2))
    else:
        print(f"Source-only rows {args.first}–{args.last}, {len(block['ordered_sources'])} units, "
              f"{len(block['expected_exact_exports'])} exports, "
              f"{len(block['expected_exact_declaration_bindings'])} declarations, "
              f"{len(block['expected_type_bindings'])} types.")

