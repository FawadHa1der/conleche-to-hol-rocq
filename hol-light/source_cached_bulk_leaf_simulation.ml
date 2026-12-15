(* Concrete rebuild and leaf simulations. Rebuilds preserve CState
   exactly. Leaf calls use the explicit smaller-record induction
   hypothesis and produce a genuine pure-mirror fuel witness. *)
open Con_leche;;
open Source_inference;;
open Source_cached_calls;;
open Source_cached_inference_operations;;
open Source_cached_inference_loops;;
open Source_cached_bulk_mirrors;;
open Source_cached_call_composition;;
open Source_cached_effect_simulation;;
open Source_cached_memo_lanes;;
open Source_cached_invariant;;
open Source_fuel_run_composition;;
let SOURCE_CACHED_LAMS_OUT_EXACT = prove
 (`!stack d j cur st. source_cachedInferLamsOut stack d j cur st=
   INR(source_bulkLamsRebuild stack d j cur,st)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_INFER_LAMS_OUT;SOURCE_BULK_LAMS_REBUILD;
   SOURCE_CACHED_ABSTRACT_RANGE;SOURCE_CACHED_BIND;SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND]);;
let SOURCE_CACHED_PIS_OUT_EXACT = prove
 (`!stack v st. source_cachedInferPisOut stack v st=INR(source_bulkPisRebuild stack v,st)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_INFER_PIS_OUT;SOURCE_BULK_PIS_REBUILD;SOURCE_CACHED_PURE]);;
let SOURCE_CACHED_LAMS_LEAF_RUN = prove
 (`!r d t k fvs stack st value next.
   source_cachedInferLamsLeaf r d t k fvs stack st=INR(value,next) <=>
   ?bt. source_cachedCallInfer r(d+k)(source_instantiateList(REVERSE fvs)t 0)st=INR(bt,next) /\
    value=source_bulkLamsRebuild stack d(k-1)(source_abstractRange d k 0 bt)`,
  REWRITE_TAC[SOURCE_CACHED_INFER_LAMS_LEAF;SOURCE_CACHED_BIND_RUN;
   SOURCE_CACHED_INST_REV_RUN;SOURCE_CACHED_ABSTRACT_RANGE_RUN;
   SOURCE_CACHED_LAMS_OUT_EXACT;injectivity "sum";PAIR_EQ] THEN MESON_TAC[]);;
let SOURCE_CACHED_PIS_LEAF_RUN = prove
 (`!r d t k fvs stack st value next.
   source_cachedInferPisLeaf r d t k fvs stack st=INR(value,next) <=>
   ?bt v interim.
    source_cachedCallInfer r(d+k)(source_instantiateList(REVERSE fvs)t 0)st=INR(bt,interim) /\
    source_cachedCallWhnf r(d+k)bt interim=INR(ESort v,next) /\
    value=ESort(source_bulkPisRebuild stack v)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[SOURCE_CACHED_INFER_PIS_LEAF;SOURCE_CACHED_BIND_RUN;
     SOURCE_CACHED_INST_REV_RUN] THEN REPEAT STRIP_TAC THEN
    (fun ((asl,w)as g)->
     let is_match t=try let f,args=strip_comb t in fst(dest_const f)="_MATCH" && length args=2 with _->false in
     let clause=find(fun th->can(find_term is_match)(concl th))(map snd asl) in
     let scrutinee=hd(snd(strip_comb(find_term is_match(concl clause)))) in
     STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC scrutinee(cases "kexpr"))g) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_THROW;distinctness "sum";SOURCE_CACHED_BIND_RUN;
     SOURCE_CACHED_PIS_OUT_EXACT;SOURCE_CACHED_PURE_RUN;injectivity "sum";PAIR_EQ]) THEN
    ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_INFER_PIS_LEAF;SOURCE_CACHED_BIND;SOURCE_CACHED_INST_REV;
     SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND;SOURCE_CACHED_PIS_OUT_EXACT]]);;
let SOURCE_CACHED_WHNF_RUN_LOCAL = prove
 (`!mode env r d e st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d e /\ source_cachedCallWhnf r d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d e)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_CALLS_SIM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`SourceMemoWhnf`;`d:num`;`e:kexpr`]) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_UNARY_CALL;SOURCE_CACHED_UNARY_PURE;SOURCE_CACHED_RESULT_SIM] THEN
  ASM_MESON_TAC[]);;
let SOURCE_CACHED_LAMS_LEAF_FROM_RECURSIVE_CALLS = prove
 (`!mode env r d t k fvs stack st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame(d+k)(source_instantiateList(REVERSE fvs)t 0) /\
   source_cachedInferLamsLeaf r d t k fvs stack st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_bulkLamsLeaf(source_pureKnot mode fuel)env d t k(REVERSE fvs)stack)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_LAMS_LEAF_RUN] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d+k:num`;
    `source_instantiateList(REVERSE fvs)t 0`;`st:source_cached_state`;`bt:kexpr`;
    `next:source_cached_state`] SOURCE_CACHED_INFER_RUN_LOCAL) THEN
  ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_BULK_LAMS_LEAF_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_TAC `fuel:num`))) THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`fuel:num`;`bt:kexpr`] THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_BULK_PIS_LEAF_WITNESS = prove
 (`!mode env d t k fvs stack bt v.
   source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env(d+k)
    (source_instantiateList fvs t 0))bt /\
   source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env(d+k)bt)(ESort v) ==>
   source_fuelRuns(\fuel.source_bulkPisLeaf(source_pureKnot mode fuel)env d t k fvs stack)
    (ESort(source_bulkPisRebuild stack v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\fuel.source_call_infer(source_pureKnot mode fuel)env(d+k)(source_instantiateList fvs t 0)`;
    `\fuel.source_call_whnf(source_pureKnot mode fuel)env(d+k)bt`;
    `bt:kexpr`;`ESort v`] SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL[`SourceMemoInfer`;`mode:source_mode`;`env:kenv`;`d+k:num`;
      `source_instantiateList fvs t 0`]SOURCE_KNOT_UNARY_FAMILY_MONOTONE) THEN
    MP_TAC(SPECL[`SourceMemoWhnf`;`mode:source_mode`;`env:kenv`;`d+k:num`;`bt:kexpr`]
      SOURCE_KNOT_UNARY_FAMILY_MONOTONE) THEN
    REWRITE_TAC[SOURCE_CACHED_UNARY_PURE] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_BULK_PIS_LEAF_RUN] THEN MESON_TAC[]]);;
let SOURCE_CACHED_PIS_LEAF_FROM_RECURSIVE_CALLS = prove
 (`!mode env r d t k fvs stack st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame(d+k)(source_instantiateList(REVERSE fvs)t 0) /\
   source_cachedInferPisLeaf r d t k fvs stack st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_bulkPisLeaf(source_pureKnot mode fuel)env d t k(REVERSE fvs)stack)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_PIS_LEAF_RUN] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d+k:num`;
    `source_instantiateList(REVERSE fvs)t 0`;`st:source_cached_state`;`bt:kexpr`;
    `interim:source_cached_state`] SOURCE_CACHED_INFER_RUN_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d+k:num`;
    `bt:kexpr`;`interim:source_cached_state`;`ESort v`;`next:source_cached_state`]
    SOURCE_CACHED_WHNF_RUN_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_BULK_PIS_LEAF_WITNESS THEN EXISTS_TAC `bt:kexpr` THEN
  ASM_REWRITE_TAC[]);;
let source_cached_bulk_leaf_simulation_theorems=[
 "SOURCE_CACHED_LAMS_OUT_EXACT",SOURCE_CACHED_LAMS_OUT_EXACT;
 "SOURCE_CACHED_PIS_OUT_EXACT",SOURCE_CACHED_PIS_OUT_EXACT;
 "SOURCE_CACHED_LAMS_LEAF_RUN",SOURCE_CACHED_LAMS_LEAF_RUN;
 "SOURCE_CACHED_PIS_LEAF_RUN",SOURCE_CACHED_PIS_LEAF_RUN;
 "SOURCE_CACHED_WHNF_RUN_LOCAL",SOURCE_CACHED_WHNF_RUN_LOCAL;
 "SOURCE_CACHED_LAMS_LEAF_FROM_RECURSIVE_CALLS",SOURCE_CACHED_LAMS_LEAF_FROM_RECURSIVE_CALLS;
 "SOURCE_BULK_PIS_LEAF_WITNESS",SOURCE_BULK_PIS_LEAF_WITNESS;
 "SOURCE_CACHED_PIS_LEAF_FROM_RECURSIVE_CALLS",SOURCE_CACHED_PIS_LEAF_FROM_RECURSIVE_CALLS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED BULK LEAF SIMULATION VERIFIED] %s\n%!" name)source_cached_bulk_leaf_simulation_theorems;;
