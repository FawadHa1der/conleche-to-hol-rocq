(* The four unary entry points retain five distinct maps because whnfCore
   has cheap and full lanes. The binary map is the active tower's defeq
   map; the eager tower is entered through source_cachedWithEager. *)
open Con_leche;;
open Source_cached_control;;
open Source_cached_invariant;;
open Source_cached_level_operation;;
open Source_cached_key_depth;;
open Source_knot;;
open Source_inference;;
open Source_lambda;;
open Source_syntax;;
open Source_shift_calls;;
open Source_structural_knot;;
let source_memo_lane_INDUCT,source_memo_lane_RECURSION = define_type
 "source_memo_lane = SourceMemoCore bool | SourceMemoWhnf | SourceMemoInfer | SourceMemoIO";;
let SOURCE_MODE_UNARY = new_recursive_definition source_mode_memos_RECURSION
 `!wc cheap wh infer io eq lane.
   source_modeUnary lane(SourceModeMemos wc cheap wh infer io eq)=
    match lane with SourceMemoCore c -> if c then cheap else wc
     | SourceMemoWhnf -> wh | SourceMemoInfer -> infer | SourceMemoIO -> io`;;
let SOURCE_MODE_BINARY = new_recursive_definition source_mode_memos_RECURSION
 `!wc cheap wh infer io eq. source_modeBinary(SourceModeMemos wc cheap wh infer io eq)=eq`;;
let SOURCE_MODE_STORE_UNARY = new_recursive_definition source_mode_memos_RECURSION
 `!wc cheap wh infer io eq lane key value.
   source_modeStoreUnary lane key value(SourceModeMemos wc cheap wh infer io eq)=
    match lane with
      SourceMemoCore c -> if c then SourceModeMemos wc(source_memoInsert key value cheap)wh infer io eq
        else SourceModeMemos(source_memoInsert key value wc)cheap wh infer io eq
     | SourceMemoWhnf -> SourceModeMemos wc cheap(source_memoInsert key value wh)infer io eq
     | SourceMemoInfer -> SourceModeMemos wc cheap wh(source_memoInsert key value infer)io eq
     | SourceMemoIO -> SourceModeMemos wc cheap wh infer(source_memoInsert key value io)eq`;;
let SOURCE_MODE_STORE_BINARY = new_recursive_definition source_mode_memos_RECURSION
 `!wc cheap wh infer io eq a b value.
   source_modeStoreBinary a b value(SourceModeMemos wc cheap wh infer io eq)=
    SourceModeMemos wc cheap wh infer io(source_memoInsert(a,b)value eq)`;;
let SOURCE_CACHED_SET_ACTIVE = new_recursive_definition source_cached_state_RECURSION
 `!ty val rule active simp nz eqv inst eager active'.
   source_cachedSetActive active'(SourceCachedState ty val rule active simp nz eqv inst eager)=
    SourceCachedState ty val rule active' simp nz eqv inst eager`;;
let SOURCE_CACHED_UNARY_PURE = new_recursive_definition source_memo_lane_RECURSION
 `(!c r env d e. source_cachedUnaryPure(SourceMemoCore c)r env d e=source_call_whnfcore r c env d e) /\
  (!r env d e. source_cachedUnaryPure SourceMemoWhnf r env d e=source_call_whnf r env d e) /\
  (!r env d e. source_cachedUnaryPure SourceMemoInfer r env d e=source_call_infer r env d e) /\
  (!r env d e. source_cachedUnaryPure SourceMemoIO r env d e=source_call_inferio r env d e)`;;
let SOURCE_CACHED_UNARY_BODY = new_recursive_definition source_memo_lane_RECURSION
 `(!c mode r env d e. source_cachedUnaryBody(SourceMemoCore c)mode r env d e=
     source_whnfCoreBody mode r env c d e) /\
  (!mode r env d e. source_cachedUnaryBody SourceMemoWhnf mode r env d e=source_whnfBody r env d e) /\
  (!mode r env d e. source_cachedUnaryBody SourceMemoInfer mode r env d e=source_inferFullBody r env d e) /\
  (!mode r env d e. source_cachedUnaryBody SourceMemoIO mode r env d e=source_inferOnlyBody(source_ioView r)env d e)`;;
let SOURCE_CACHED_UNARY_KNOT_SUC = prove
 (`!lane mode fuel env d e.
   source_cachedUnaryPure lane(source_pureKnot mode(SUC fuel))env d e=
    source_cachedUnaryBody lane mode(source_pureKnot mode fuel)env d e`,
  MATCH_MP_TAC source_memo_lane_INDUCT THEN
  REWRITE_TAC[SOURCE_CACHED_UNARY_PURE;SOURCE_CACHED_UNARY_BODY;
    SOURCE_KNOT_CORE_SLOT;SOURCE_KNOT_WHNF_SLOT;SOURCE_KNOT_INFER_SLOT;SOURCE_KNOT_IO_SLOT]);;
let SOURCE_CACHED_UNARY_UNIFORM = prove
 (`!lane mode env fuel d e value.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\
   source_projectionScoped env /\ source_frame d e /\
   source_cachedUnaryBody lane mode(source_pureKnot mode fuel)env d e=INR value ==>
   !d'. source_wscoped d' e ==>
    source_cachedUnaryPure lane(source_pureKnot mode(SUC fuel))env d' e=INR value`,
  MATCH_MP_TAC source_memo_lane_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM SOURCE_CACHED_UNARY_KNOT_SUC;SOURCE_CACHED_UNARY_PURE] THEN
  MESON_TAC[SOURCE_CACHED_KNOT_UNARY_DEPTH]);;
let SOURCE_CACHED_BINARY_UNIFORM = prove
 (`!mode env fuel d a b value.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\
   source_projectionScoped env /\ source_frame d a /\ source_frame d b /\
   source_defeqBody mode(source_pureKnot mode fuel)env d a b=INR value ==>
   !d'. source_wscoped d' a /\ source_wscoped d' b ==>
    source_call_defeq(source_pureKnot mode(SUC fuel))env d' a b=INR value`,
  REWRITE_TAC[GSYM SOURCE_KNOT_DEFEQ_SLOT] THEN MESON_TAC[SOURCE_CACHED_KNOT_BINARY_DEPTH]);;
let SOURCE_CACHED_UNARY_FRAMES = prove
 (`!lane mode env fuel d e value.
   source_envScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   source_frame d e /\ source_cachedUnaryPure lane(source_pureKnot mode fuel)env d e=INR value ==>
   source_frame d value`,
  MATCH_MP_TAC source_memo_lane_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CACHED_UNARY_PURE] THEN
  MESON_TAC[SOURCE_STRUCTURAL_KNOT_FRAMES;SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES]);;
let SOURCE_CACHED_MODE_LANES = prove
 (`!mode env memos. source_cachedModeOK mode env memos <=>
   (!lane key value. source_modeUnary lane memos key=SOME value ==>
     ?fuel. !d. source_wscoped d key ==>
      source_cachedUnaryPure lane(source_pureKnot mode fuel)env d key=INR value) /\
   (!a b value. source_modeBinary memos(a,b)=SOME value ==>
     ?fuel. !d. source_wscoped d a /\ source_wscoped d b ==>
      source_call_defeq(source_pureKnot mode fuel)env d a b=INR value)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`memos:source_mode_memos`,`memos:source_mode_memos`) THEN
  MATCH_MP_TAC source_mode_memos_INDUCT THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CACHED_MODE_OK;SOURCE_MODE_BINARY] THEN EQ_TAC THENL
   [DISCH_THEN(fun fields ->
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
        ACCEPT_TAC binary])]);;
let SOURCE_CACHED_UNARY_HIT = prove
 (`!lane mode env memos d e value.
   source_cachedModeOK mode env memos /\ source_modeUnary lane memos e=SOME value /\
   source_wscoped d e ==>
   ?fuel. source_cachedUnaryPure lane(source_pureKnot mode fuel)env d e=INR value`,
  MESON_TAC[SOURCE_CACHED_MODE_LANES]);;
let SOURCE_CACHED_BINARY_HIT = prove
 (`!mode env memos d a b value.
   source_cachedModeOK mode env memos /\ source_modeBinary memos(a,b)=SOME value /\
   source_wscoped d a /\ source_wscoped d b ==>
   ?fuel. source_call_defeq(source_pureKnot mode fuel)env d a b=INR value`,
  MESON_TAC[SOURCE_CACHED_MODE_LANES]);;
let SOURCE_CACHED_SET_ACTIVE_OK = prove
 (`!mode env st active. source_cachedOK mode env st /\ source_cachedModeOK mode env active ==>
   source_cachedOK mode env(source_cachedSetActive active st)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`st:source_cached_state`,`st:source_cached_state`) THEN
  MATCH_MP_TAC source_cached_state_INDUCT THEN
  REWRITE_TAC[SOURCE_CACHED_OK;SOURCE_CACHED_RESIDUE;SOURCE_CACHED_SET_ACTIVE;
    SOURCE_CACHED_TYPES;SOURCE_CACHED_VALUES;SOURCE_CACHED_RULES;SOURCE_CACHED_ACTIVE;
    SOURCE_CACHED_SIMP;SOURCE_CACHED_NONZERO;SOURCE_CACHED_EQUIV;SOURCE_CACHED_INST;SOURCE_CACHED_EAGER] THEN
  MESON_TAC[]);;
let source_cached_memo_lanes_theorems=[
 "SOURCE_CACHED_UNARY_KNOT_SUC",SOURCE_CACHED_UNARY_KNOT_SUC;
 "SOURCE_CACHED_UNARY_UNIFORM",SOURCE_CACHED_UNARY_UNIFORM;
 "SOURCE_CACHED_BINARY_UNIFORM",SOURCE_CACHED_BINARY_UNIFORM;
 "SOURCE_CACHED_UNARY_FRAMES",SOURCE_CACHED_UNARY_FRAMES;
 "SOURCE_CACHED_MODE_LANES",SOURCE_CACHED_MODE_LANES;
 "SOURCE_CACHED_UNARY_HIT",SOURCE_CACHED_UNARY_HIT;
 "SOURCE_CACHED_BINARY_HIT",SOURCE_CACHED_BINARY_HIT;
 "SOURCE_CACHED_SET_ACTIVE_OK",SOURCE_CACHED_SET_ACTIVE_OK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED MEMO LANES VERIFIED] %s\n%!" name)source_cached_memo_lanes_theorems;;
