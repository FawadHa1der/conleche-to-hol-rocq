(* Literal structure eta/unit certificates and their ordered fallback.
   The capability and reserved-name guards are the actual source guards;
   no semantic eta, carrier or non-Prop premise is an executed test. *)
open Con_leche;;
open Plain_rule;;
open Source_inference;;
open Source_lambda;;
open Source_quick;;
open Source_certificates;;
open Source_syntax;;
open Source_projection;;
open Source_nat_reduction;;
open Source_indexed_env;;
open Source_cached_calls;;
open Source_cached_effect_simulation;;
open Source_cached_proof_irrelevance;;
open Source_cached_bulk_leaf_simulation;;
open Source_cached_comparison_lists;;
open Source_cached_major_rescue;;
open Source_fuel_run_composition;;
open Source_success_refinement;;
open Source_knot_fuel_monotone;;
open Source_refinement_inference;;
open Source_refinement_primitives;;
open Source_refinement_certificates;;
let SOURCE_INDEXED_ETA_CTOR_SHAPE = new_definition
 `source_indexedEtaCtorShape fe a <=> match getAppFn a with EConst c us->
   (match source_indexedFind fe c with SOME(CICtor cv np nf)->LENGTH(getAppArgs a)=np+nf
    | _->F) | _->F`;;
let SOURCE_CACHED_TYPE_WHNF = new_definition
 `source_cachedTypeWhnf r d e=source_cachedBind(source_cachedCallIO r d e)(source_cachedCallWhnf r d)`;;
let SOURCE_ORIGINAL_TYPE_WHNF = new_definition
 `source_originalTypeWhnf r env d e=source_bind(source_call_inferio r env d e)(source_call_whnf r env d)`;;
let SOURCE_CACHED_STRUCT_ETA_WITH = new_definition
 `source_cachedStructEtaWith r fe d a b wtb=match getAppFn a with EConst c us->
   (match source_indexedFind fe c with SOME(CICtor cvc cnP cnF)->
    if LENGTH(getAppArgs a)=cnP+cnF then(match getAppFn wtb with EConst tn vs->
     (match source_indexedFind fe tn with SOME(CIIndAll cvT caps)->
      if caps_eta caps /\ caps_etaCtor caps=c /\ ~MEM tn source_reservedBasisNames /\
       ~MEM c source_reservedBasisNames /\ LENGTH(getAppArgs wtb)=caps_etaParams caps /\
       LENGTH vs=LENGTH(cv_lparams cvT) /\ cv_lparams cvc=cv_lparams cvT /\
       source_indexedTowerSlots fe tn(caps_etaFields caps) then
        source_cachedBind(source_cachedEquivList us vs)(\levels.
         source_cachedBind(source_cachedLiftFueled SourceUniverseMismatch levels)(\ul.if ul then
          source_cachedBind(source_cachedDefeqList(rule_take(caps_etaParams caps)(getAppArgs a))r d(getAppArgs wtb))
           (\ps.if ps then source_cachedBind(source_cachedProjNodes(source_indices(caps_etaFields caps))tn b)
             (source_cachedDefeqList(rule_drop(caps_etaParams caps)(getAppArgs a))r d)
            else source_cachedPure F) else source_cachedPure F))
       else source_cachedPure F | _->source_cachedPure F) | _->source_cachedPure F)
     else source_cachedPure F | _->source_cachedPure F) | _->source_cachedPure F`;;
let SOURCE_CACHED_STRUCT_ETA_CERT = new_definition
 `source_cachedStructEtaCert r fe d a b=if source_indexedEtaCtorShape fe a then
   source_cachedBind(source_cachedTypeWhnf r d b)(source_cachedStructEtaWith r fe d a b)
   else source_cachedPure F`;;
let SOURCE_CACHED_STRUCT_UNIT_CERT = new_definition
 `source_cachedStructUnitCert r fe d a b=source_cachedBind(source_cachedTypeWhnf r d a)(\wta.
   match getAppFn wta with EConst tn us->
    (match source_indexedFind fe tn with SOME(CIIndAll cvT caps)->
     if caps_unitlike caps /\ ~MEM tn source_reservedBasisNames /\
      LENGTH(getAppArgs wta)=caps_unitParams caps /\ LENGTH us=LENGTH(cv_lparams cvT) then
       source_cachedBind(source_cachedTypeWhnf r d b)(\wtb.match wtb with
        EForall A B->source_cachedPure F | _->source_cachedCallDefeq r d wta wtb)
      else source_cachedPure F | _->source_cachedPure F) | _->source_cachedPure F)`;;
let SOURCE_CACHED_STUCK_IRREL = new_definition
 `source_cachedStuckIrrel r fe d a b=source_cachedBind(source_cachedStructEtaCert r fe d a b)
   (\ea.if ea then source_cachedPure T else
    source_cachedBind(source_cachedStructEtaCert r fe d b a)(\eb.if eb then source_cachedPure T else
     source_cachedBind(source_cachedStructUnitCert r fe d a b)
      (\eu.if eu then source_cachedPure T else source_cachedProofIrrel r d a b)))`;;
let SOURCE_INDEXED_ETA_SHAPE_EQ = prove
 (`!fe env a.(!name.source_indexedFind fe name=Env_find env name) ==>
   (source_indexedEtaCtorShape fe a <=> source_etaCtorShape env a)`,
  SIMP_TAC[SOURCE_INDEXED_ETA_CTOR_SHAPE;SOURCE_ETA_CTOR_SHAPE]);;
let SOURCE_KNOT_STRUCTURAL_MONOTONE = prove
 (`(!mode env d e.source_fuelMonotone
    (\fuel.source_originalTypeWhnf(source_pureKnot mode fuel)env d e)) /\
   (!mode env d a b wtb.source_fuelMonotone
    (\fuel.source_structEtaCertWith(source_pureKnot mode fuel)env d a b wtb)) /\
   (!mode env d a b.source_fuelMonotone
    (\fuel.source_structEtaCert(source_pureKnot mode fuel)env d a b)) /\
   (!mode env d a b.source_fuelMonotone
    (\fuel.source_structUnitCert(source_pureKnot mode fuel)env d a b)) /\
   (!mode env d a b.source_fuelMonotone
    (\fuel.source_stuckIrrel(source_pureKnot mode fuel)env d a b))`,
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ORIGINAL_TYPE_WHNF] THEN
    MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_KNOT_PROOF_CALLS_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN MESON_TAC[SOURCE_STRUCT_ETA_WITH_REFINES;
     SOURCE_STRUCT_ETA_CERT_REFINES;SOURCE_STRUCT_UNIT_CERT_REFINES;
     SOURCE_STUCK_IRREL_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]]);;
let SOURCE_CACHED_TYPE_WHNF_SIMULATION = prove
 (`!mode env r d e st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d e /\ source_cachedTypeWhnf r d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_originalTypeWhnf(source_pureKnot mode fuel)env d e)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_TYPE_WHNF;SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ty first.source_cachedCallIO r d e st=INR(ty,first) /\
   source_cachedCallWhnf r d ty first=INR(value,next)`
   (X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `first:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env first /\ source_frame d ty /\
   source_fuelRuns(\fuel.source_call_inferio(source_pureKnot mode fuel)env d e)ty`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_IO_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d ty)value`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_ORIGINAL_TYPE_WHNF;SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_PROOF_CALLS_MONOTONE] THEN
  ASM_MESON_TAC[]);;
let SOURCE_STRUCTURAL_COMPARAND_FRAMES = prove
 (`!d a b wtb n tn count.source_frame d a /\ source_frame d b /\ source_frame d wtb ==>
   ALL(source_frame d)(rule_take n(getAppArgs a)) /\
   ALL(source_frame d)(rule_drop n(getAppArgs a)) /\
   ALL(source_frame d)(getAppArgs wtb) /\
   ALL(source_frame d)(MAP(\i.EProj tn i b)(source_indices count))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_frame d)(getAppArgs a) /\ ALL(source_frame d)(getAppArgs wtb)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
  ASM_SIMP_TAC[RULE_ALL_TAKE_DROP;ALL_MAP;SOURCE_FRAME_PROJ;ALL_T]);;
let SOURCE_CACHED_STRUCT_ETA_WITH_SIMULATION = prove
 (`!mode env fe r d a b wtb st value next.
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\ source_frame d wtb /\
   source_cachedStructEtaWith r fe d a b wtb st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_structEtaCertWith(source_pureKnot mode fuel)env d a b wtb)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!tn nf.source_indexedTowerSlots fe tn nf=source_towerSlotsAll env tn nf`
   ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_MAJOR_GUARDS_EQ];ALL_TAC] THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_STRUCT_ETA_WITH;
   SOURCE_CACHED_PROJ_NODES_EXACT;SOURCE_CACHED_BIND;SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND]) THEN
  REWRITE_TAC[SOURCE_STRUCT_ETA_WITH] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN
   ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[])) THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE]) THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_DEFEQ_LIST_MONOTONE;
   SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_MONOTONE_BIND;SOURCE_FUEL_RUNS_PURE] THEN
  ASM_MESON_TAC[SOURCE_CACHED_EQUIV_LIST_CORRECT;SOURCE_CACHED_LIFT_FUELED_RUN;
   SOURCE_CACHED_DEFEQ_LIST_SIMULATION;SOURCE_STRUCTURAL_COMPARAND_FRAMES;
   SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_COMMON;
   SOURCE_KNOT_DEFEQ_LIST_MONOTONE;SOURCE_BIND_INR]);;
let SOURCE_ORIGINAL_STRUCTURAL_DECOMPOSE = prove
 (`(!r env d a b.source_structEtaCert r env d a b=
    if source_etaCtorShape env a then source_bind(source_originalTypeWhnf r env d b)
     (source_structEtaCertWith r env d a b) else INR F) /\
   (!r env d a b.source_structUnitCert r env d a b=
    source_bind(source_originalTypeWhnf r env d a)(\wta.match getAppFn wta with EConst tn us->
     (match Env_find env tn with SOME(CIIndAll cvT caps)->
      if caps_unitlike caps /\ ~MEM tn source_reservedBasisNames /\
       LENGTH(getAppArgs wta)=caps_unitParams caps /\ LENGTH us=LENGTH(cv_lparams cvT) then
        source_bind(source_originalTypeWhnf r env d b)(\wtb.match wtb with
         EForall A B->INR F | _->source_call_defeq r env d wta wtb)
       else INR F | _->INR F) | _->INR F))`,
  REWRITE_TAC[SOURCE_STRUCT_ETA_CERT;SOURCE_STRUCT_UNIT_CERT;
   SOURCE_ORIGINAL_TYPE_WHNF;SOURCE_ORIGINAL_BIND_ASSOC]);;
let SOURCE_CACHED_STRUCT_ETA_SIMULATION = prove
 (`!mode env fe r d a b st value next.
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\ source_cachedStructEtaCert r fe d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_structEtaCert(source_pureKnot mode fuel)env d a b)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedEtaCtorShape fe a=source_etaCtorShape env a` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_ETA_SHAPE_EQ];ALL_TAC] THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_STRUCT_ETA_CERT;SOURCE_CACHED_BIND_RUN]) THEN
  ASM_REWRITE_TAC[SOURCE_ORIGINAL_STRUCTURAL_DECOMPOSE] THEN
  ASM_CASES_TAC `source_etaCtorShape env a` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_STRUCTURAL_MONOTONE] THEN
  ASM_MESON_TAC[SOURCE_CACHED_TYPE_WHNF_SIMULATION;SOURCE_CACHED_STRUCT_ETA_WITH_SIMULATION;
   SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE]);;
let SOURCE_CACHED_STRUCT_UNIT_SIMULATION = prove
 (`!mode env fe r d a b st value next.
   (!name.source_indexedFind fe name=Env_find env name) /\
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\ source_cachedStructUnitCert r fe d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_structUnitCert(source_pureKnot mode fuel)env d a b)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_STRUCT_UNIT_CERT;SOURCE_CACHED_BIND_RUN]) THEN
  ASM_REWRITE_TAC[SOURCE_ORIGINAL_STRUCTURAL_DECOMPOSE] THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN
   ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN])) THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_STRUCTURAL_MONOTONE;
   SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_FUEL_MONOTONE_BIND;
   SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_RUNS_PURE] THEN
  ASM_MESON_TAC[SOURCE_CACHED_TYPE_WHNF_SIMULATION;SOURCE_CACHED_DEFEQ_RUN_LOCAL;
   SOURCE_FUEL_RUNS_BIND;SOURCE_FUEL_RUNS_COMMON;SOURCE_KNOT_STRUCTURAL_MONOTONE;
   SOURCE_KNOT_BINARY_FAMILY_MONOTONE]);;
let SOURCE_CACHED_STUCK_IRREL_SIMULATION = prove
 (`!mode env fe r d a b st value next.
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\ source_cachedStuckIrrel r fe d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_stuckIrrel(source_pureKnot mode fuel)env d a b)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_STUCK_IRREL;SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_STUCK_IRREL] THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_STRUCTURAL_MONOTONE;
   SOURCE_FUEL_MONOTONE_BIND;SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_RUNS_PURE] THEN
  ASM_MESON_TAC[SOURCE_CACHED_STRUCT_ETA_SIMULATION;SOURCE_CACHED_STRUCT_UNIT_SIMULATION;
   SOURCE_CACHED_PROOF_IRREL_SIMULATION;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN;
   SOURCE_FUEL_RUNS_BIND;SOURCE_FUEL_RUNS_COMMON;SOURCE_KNOT_STRUCTURAL_MONOTONE;
   SOURCE_PROOF_IRREL_REFINES;SOURCE_FUEL_MONOTONE;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let source_cached_structural_equality_theorems=[
 "SOURCE_INDEXED_ETA_SHAPE_EQ",SOURCE_INDEXED_ETA_SHAPE_EQ;
 "SOURCE_KNOT_STRUCTURAL_MONOTONE",SOURCE_KNOT_STRUCTURAL_MONOTONE;
 "SOURCE_CACHED_TYPE_WHNF_SIMULATION",SOURCE_CACHED_TYPE_WHNF_SIMULATION;
 "SOURCE_STRUCTURAL_COMPARAND_FRAMES",SOURCE_STRUCTURAL_COMPARAND_FRAMES;
 "SOURCE_CACHED_STRUCT_ETA_WITH_SIMULATION",SOURCE_CACHED_STRUCT_ETA_WITH_SIMULATION;
 "SOURCE_ORIGINAL_STRUCTURAL_DECOMPOSE",SOURCE_ORIGINAL_STRUCTURAL_DECOMPOSE;
 "SOURCE_CACHED_STRUCT_ETA_SIMULATION",SOURCE_CACHED_STRUCT_ETA_SIMULATION;
 "SOURCE_CACHED_STRUCT_UNIT_SIMULATION",SOURCE_CACHED_STRUCT_UNIT_SIMULATION;
 "SOURCE_CACHED_STUCK_IRREL_SIMULATION",SOURCE_CACHED_STUCK_IRREL_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED STRUCTURAL EQUALITY VERIFIED] %s\n%!" name)source_cached_structural_equality_theorems;;
