(* CoreC.reduceNatI at logical indexed views. The binary factoring keeps
   the literal-gated second operand and the unsupported-native branch.
   It introduces no semantic test into the executed dispatcher. *)
open Con_leche;;
open Source_inference;;
open Source_native;;
open Source_literal_ops;;
open Source_syntax;;
open Source_io;;
open Source_indexed_env;;
open Source_indexed_literal_guards;;
open Source_cached_calls;;
open Source_cached_effect_simulation;;
open Source_cached_bulk_leaf_simulation;;
open Source_cached_memo_lanes;;
open Source_fuel_run_composition;;
open Source_success_refinement;;
open Source_refinement_inference;;
open Source_refinement_primitives;;
open Source_knot_fuel_monotone;;
open Source_normal_frames;;
let SOURCE_INDEXED_NAT_OP_STORED = new_definition
 `source_indexedNatOpStored fe c <=> match source_indexedFind fe c with
   SOME(CIDefn cv value hint)->T | _->F`;;
let SOURCE_CACHED_NAT_PAIR = new_definition
 `source_cachedNatPair r d c failOnLits a b=
   source_cachedBind(source_cachedCallWhnf r d a)(\wa.
    match source_rawNatLit wa with NONE->source_cachedPure NONE | SOME n1->
     source_cachedBind(source_cachedCallWhnf r d b)(\wb.
      match source_rawNatLit wb with NONE->source_cachedPure NONE | SOME n2->
       if failOnLits then source_cachedThrow(MK_source_error SourceUnsupported SourceNativeNatUnsupported)
       else source_cachedPure(source_natOpResult c n1 n2)))`;;
let SOURCE_NAT_PAIR = new_definition
 `source_natPair r env d c failOnLits a b=
   source_bind(source_call_whnf r env d a)(\wa.
    match source_rawNatLit wa with NONE->INR NONE | SOME n1->
     source_bind(source_call_whnf r env d b)(\wb.
      match source_rawNatLit wb with NONE->INR NONE | SOME n2->
       if failOnLits then source_fail SourceUnsupported SourceNativeNatUnsupported
       else INR(source_natOpResult c n1 n2)))`;;
let SOURCE_CACHED_REDUCE_NAT = new_definition
 `source_cachedReduceNat r fe d e=match e with
   EApp(EConst c [])a->if c=natSuccName /\ source_indexedNatSupported fe then
    source_cachedBind(source_cachedCallWhnf r d a)(\wa.
     match source_rawNatLit wa with SOME n->source_cachedPure(SOME(ELit(LitNat(n+1))))
      | NONE->source_cachedPure NONE) else source_cachedPure NONE
  | EApp(EApp(EConst c [])a)b->
    if MEM c source_natBinaryNames /\ source_indexedNatOpStored fe c then
     source_cachedNatPair r d c F a b
    else if MEM c source_natWfNames /\ source_indexedNatSupported fe then
     source_cachedNatPair r d c T a b else source_cachedPure NONE
  | _->source_cachedPure NONE`;;
let SOURCE_INDEXED_NAT_OP_STORED_EQ = prove
 (`!fe env c. (!name.source_indexedFind fe name=Env_find env name) ==>
   (source_indexedNatOpStored fe c <=> source_natOpStored env c)`,
  SIMP_TAC[SOURCE_INDEXED_NAT_OP_STORED;SOURCE_NAT_OP_STORED]);;
let SOURCE_CACHED_NAT_PAIR_TRACE = prove
 (`!r d c failOnLits a b st value next.
   source_cachedNatPair r d c failOnLits a b st=INR(value,next) <=>
   ?wa afterFirst.source_cachedCallWhnf r d a st=INR(wa,afterFirst) /\
    ((source_rawNatLit wa=NONE /\ value=NONE /\ next=afterFirst) \/
     (?n1 wb.source_rawNatLit wa=SOME n1 /\
       source_cachedCallWhnf r d b afterFirst=INR(wb,next) /\
       ((source_rawNatLit wb=NONE /\ value=NONE) \/
        (?n2.source_rawNatLit wb=SOME n2 /\ ~failOnLits /\ value=source_natOpResult c n1 n2))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_NAT_PAIR;SOURCE_CACHED_BIND_RUN] THEN
  EQ_TAC THENL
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
    ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN;SOURCE_CACHED_THROW;distinctness "sum"]]);;
let SOURCE_CACHED_NAT_PAIR_SIMULATION = prove
 (`!mode env r d c failOnLits a b st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\
   source_cachedNatPair r d c failOnLits a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_natPair(source_pureKnot mode fuel)env d c failOnLits a b)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:source_cached_calls`;`d:num`;`c:kname`;`failOnLits:bool`;`a:kexpr`;`b:kexpr`;
    `st:source_cached_state`;`value:kexpr option`;`next:source_cached_state`]SOURCE_CACHED_NAT_PAIR_TRACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `wa:kexpr`
    (X_CHOOSE_THEN `afterFirst:source_cached_state`(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_cachedOK mode env afterFirst /\
    source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d a)wa`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
    (X_CHOOSE_THEN `n1:num`(X_CHOOSE_THEN `wb:kexpr`
      (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d a)wa` THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_NAT_PAIR;SOURCE_BIND_INR];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
    source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d b)wb`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
  MP_TAC(ISPECL [`\fuel.source_call_whnf(source_pureKnot mode fuel)env d a`;
    `\fuel.source_call_whnf(source_pureKnot mode fuel)env d b`;`wa:kexpr`;`wb:kexpr`]SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    DISCH_THEN(X_CHOOSE_TAC `fuel:num`)] THEN
  ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 STRIP_ASSUME_TAC(X_CHOOSE_THEN `n2:num` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_NAT_PAIR;SOURCE_BIND_INR]);;
let SOURCE_CACHED_NATIVE_SUCC_SIMULATION = prove
 (`!mode env r d a st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\ source_frame d a /\
   source_cachedBind(source_cachedCallWhnf r d a)(\wa.
     match source_rawNatLit wa with SOME n->source_cachedPure(SOME(ELit(LitNat(n+1))))
      | NONE->source_cachedPure NONE)st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_bind(source_call_whnf(source_pureKnot mode fuel)env d a)(\wa.
     match source_rawNatLit wa with SOME n->INR(SOME(ELit(LitNat(n+1)))) | NONE->INR NONE))value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedOK mode env interim /\
    source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d a)middle`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `source_rawNatLit middle`(cases "option")) THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d a)middle` THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN EXISTS_TAC `fuel:num` THEN
  ASM_REWRITE_TAC[SOURCE_BIND_INR]);;
let SOURCE_NAT_PAIR_NORMAL = prove
 (`!r env d c a b. source_natPair r env d c F a b=
   source_bind(source_call_whnf r env d a)(\wa.
    match source_rawNatLit wa with NONE->INR NONE | SOME n1->
     source_bind(source_call_whnf r env d b)(\wb.
      match source_rawNatLit wb with NONE->INR NONE | SOME n2->INR(source_natOpResult c n1 n2)))`,
  REWRITE_TAC[SOURCE_NAT_PAIR]);;
let SOURCE_NAT_PAIR_UNSUPPORTED = prove
 (`!r env d c a b. source_natPair r env d c T a b=
   source_bind(source_call_whnf r env d a)(\wa.
    match source_rawNatLit wa with NONE->INR NONE | SOME n1->
     source_bind(source_call_whnf r env d b)(\wb.
      match source_rawNatLit wb with NONE->INR NONE | SOME n2->
       source_fail SourceUnsupported SourceNativeNatUnsupported))`,
  REWRITE_TAC[SOURCE_NAT_PAIR]);;
let source_cached_nat_pair_simulation_cases =
 List.map(fun flag->REWRITE_RULE[SOURCE_NAT_PAIR]
  (GEN_ALL(INST[flag,`failOnLits:bool`](SPEC_ALL SOURCE_CACHED_NAT_PAIR_SIMULATION))))[`F`;`T`];;
let SOURCE_CACHED_REDUCE_NAT_SIMULATION = prove
 (`!mode env fe r d e st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\ source_frame d e /\
   source_cachedReduceNat r fe d e st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_reduceNat(source_pureKnot mode fuel)env d e)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedNatSupported fe=source_natLitSupported env /\
    (!c.source_indexedNatOpStored fe c=source_natOpStored env c)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_NAT_SUPPORTED_EQ;SOURCE_INDEXED_NAT_OP_STORED_EQ];ALL_TAC] THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_REDUCE_NAT]) THEN
  REWRITE_TAC[SOURCE_REDUCE_NAT] THEN
  REPEAT(FIRST[source_refinement_cond_tac;source_refinement_match_case_tac] THEN
    ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[])) THEN
  ASM_MESON_TAC(source_cached_nat_pair_simulation_cases @
    [SOURCE_CACHED_NATIVE_SUCC_SIMULATION;SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE;SOURCE_FRAME_APP]));;
let SOURCE_CACHED_NATIVE_OUTPUT_FRAME = prove
 (`!mode env fe r d e st out next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\ source_frame d e /\
   source_cachedReduceNat r fe d e st=INR(SOME out,next) ==>
   source_cachedOK mode env next /\ source_frame d out`,
  MESON_TAC[SOURCE_CACHED_REDUCE_NAT_SIMULATION;SOURCE_FUEL_RUNS;SOURCE_NATIVE_OUTPUT_FRAME]);;
let source_cached_native_reduction_theorems=[
 "SOURCE_INDEXED_NAT_OP_STORED_EQ",SOURCE_INDEXED_NAT_OP_STORED_EQ;
 "SOURCE_CACHED_NAT_PAIR_TRACE",SOURCE_CACHED_NAT_PAIR_TRACE;
 "SOURCE_CACHED_NAT_PAIR_SIMULATION",SOURCE_CACHED_NAT_PAIR_SIMULATION;
 "SOURCE_CACHED_NATIVE_SUCC_SIMULATION",SOURCE_CACHED_NATIVE_SUCC_SIMULATION;
 "SOURCE_NAT_PAIR_NORMAL",SOURCE_NAT_PAIR_NORMAL;
 "SOURCE_NAT_PAIR_UNSUPPORTED",SOURCE_NAT_PAIR_UNSUPPORTED;
 "SOURCE_CACHED_REDUCE_NAT_SIMULATION",SOURCE_CACHED_REDUCE_NAT_SIMULATION;
 "SOURCE_CACHED_NATIVE_OUTPUT_FRAME",SOURCE_CACHED_NATIVE_OUTPUT_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED NATIVE REDUCTION VERIFIED] %s\n%!" name)source_cached_native_reduction_theorems;;
