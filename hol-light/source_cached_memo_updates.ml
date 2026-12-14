(* Uniform backing is derived from a successful body at its actual framed
   call, with one additional knot fuel. No shared fuel bound is selected. *)
open Con_leche;;
open Source_cached_control;;
open Source_cached_invariant;;
open Source_cached_level_operation;;
open Source_cached_memo_lanes;;
open Source_knot;;
open Source_inference;;
open Source_syntax;;
let SOURCE_CACHED_MODE_STORE_UNARY_BACKED = prove
 (`!lane mode env memos key value.
   source_cachedModeOK mode env memos /\
   (?fuel. !d. source_wscoped d key ==>
    source_cachedUnaryPure lane(source_pureKnot mode fuel)env d key=INR value) ==>
   source_cachedModeOK mode env(source_modeStoreUnary lane key value memos)`,
  MATCH_MP_TAC source_memo_lane_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  SPEC_TAC(`memos:source_mode_memos`,`memos:source_mode_memos`) THEN
  MATCH_MP_TAC source_mode_memos_INDUCT THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_MODE_STORE_UNARY;SOURCE_CACHED_UNARY_PURE] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_CACHED_MODE_OK;SOURCE_MEMO_INSERT] THEN
  DISCH_THEN(fun evidence ->
    let existing,inserted = CONJ_PAIR evidence in
    let certify prior =
      FIRST [ACCEPT_TAC prior;
             REPEAT GEN_TAC THEN COND_CASES_TAC THEN
             ASM_REWRITE_TAC[injectivity "option"] THEN
             ASM_MESON_TAC[prior;inserted]] in
    REPEAT CONJ_TAC THENL (List.map certify (CONJUNCTS existing))));;
let SOURCE_CACHED_MODE_STORE_BINARY_BACKED = prove
 (`!mode env memos a b value.
   source_cachedModeOK mode env memos /\
   (?fuel. !d. source_wscoped d a /\ source_wscoped d b ==>
    source_call_defeq(source_pureKnot mode fuel)env d a b=INR value) ==>
   source_cachedModeOK mode env(source_modeStoreBinary a b value memos)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`memos:source_mode_memos`,`memos:source_mode_memos`) THEN
  MATCH_MP_TAC source_mode_memos_INDUCT THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_MODE_STORE_BINARY;SOURCE_CACHED_MODE_OK;SOURCE_MEMO_INSERT] THEN
  DISCH_THEN(fun evidence ->
    let existing,inserted = CONJ_PAIR evidence in
    let certify prior =
      FIRST [ACCEPT_TAC prior;
             REPEAT GEN_TAC THEN COND_CASES_TAC THEN
             ASM_REWRITE_TAC[injectivity "option"] THENL
              [POP_ASSUM(fun th -> MAP_EVERY SUBST1_TAC
                 (CONJUNCTS (REWRITE_RULE[PAIR_EQ] th))) THEN
               DISCH_THEN (SUBST1_TAC o SYM) THEN ACCEPT_TAC inserted;
               MATCH_ACCEPT_TAC prior]] in
    REPEAT CONJ_TAC THENL (List.map certify (CONJUNCTS existing))));;
let SOURCE_CACHED_MODE_STORE_UNARY_BODY = prove
 (`!lane mode env memos d e value.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\
   source_projectionScoped env /\ source_cachedModeOK mode env memos /\ source_frame d e /\
   (?fuel. source_cachedUnaryBody lane mode(source_pureKnot mode fuel)env d e=INR value) ==>
   source_cachedModeOK mode env(source_modeStoreUnary lane e value memos)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CACHED_MODE_STORE_UNARY_BACKED THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CACHED_UNARY_UNIFORM]);;
let SOURCE_CACHED_MODE_STORE_BINARY_BODY = prove
 (`!mode env memos d a b value.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\
   source_projectionScoped env /\ source_cachedModeOK mode env memos /\
   source_frame d a /\ source_frame d b /\
   (?fuel. source_defeqBody mode(source_pureKnot mode fuel)env d a b=INR value) ==>
   source_cachedModeOK mode env(source_modeStoreBinary a b value memos)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CACHED_MODE_STORE_BINARY_BACKED THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CACHED_BINARY_UNIFORM]);;
let SOURCE_CACHED_STORE_UNARY_BODY = prove
 (`!lane mode env st d e value.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\
   source_projectionScoped env /\ source_cachedOK mode env st /\ source_frame d e /\
   (?fuel. source_cachedUnaryBody lane mode(source_pureKnot mode fuel)env d e=INR value) ==>
   source_cachedOK mode env
    (source_cachedSetActive(source_modeStoreUnary lane e value(source_cachedActive st))st)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CACHED_SET_ACTIVE_OK THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CACHED_OK;SOURCE_CACHED_MODE_STORE_UNARY_BODY]);;
let SOURCE_CACHED_STORE_BINARY_BODY = prove
 (`!mode env st d a b value.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\
   source_projectionScoped env /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\
   (?fuel. source_defeqBody mode(source_pureKnot mode fuel)env d a b=INR value) ==>
   source_cachedOK mode env
    (source_cachedSetActive(source_modeStoreBinary a b value(source_cachedActive st))st)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CACHED_SET_ACTIVE_OK THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CACHED_OK;SOURCE_CACHED_MODE_STORE_BINARY_BODY]);;
let source_cached_memo_updates_theorems=[
 "SOURCE_CACHED_MODE_STORE_UNARY_BACKED",SOURCE_CACHED_MODE_STORE_UNARY_BACKED;
 "SOURCE_CACHED_MODE_STORE_BINARY_BACKED",SOURCE_CACHED_MODE_STORE_BINARY_BACKED;
 "SOURCE_CACHED_MODE_STORE_UNARY_BODY",SOURCE_CACHED_MODE_STORE_UNARY_BODY;
 "SOURCE_CACHED_MODE_STORE_BINARY_BODY",SOURCE_CACHED_MODE_STORE_BINARY_BODY;
 "SOURCE_CACHED_STORE_UNARY_BODY",SOURCE_CACHED_STORE_UNARY_BODY;
 "SOURCE_CACHED_STORE_BINARY_BODY",SOURCE_CACHED_STORE_BINARY_BODY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED MEMO UPDATES VERIFIED] %s\n%!" name)source_cached_memo_updates_theorems;;
