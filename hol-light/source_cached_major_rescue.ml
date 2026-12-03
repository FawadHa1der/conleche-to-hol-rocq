(* Indexed raw-major rescue in CoreC order: K, structure eta, then the
   And-only arm. Projection-node construction is pure, while all invoked
   infer/whnf/equality/certificate state changes are retained. *)
open Con_leche;;
open Plain_rule;;
open Source_inference;;
open Source_major;;
open Source_major_branches;;
open Source_iota;;
open Source_frame;;
open Source_indexed_env;;
open Source_cached_calls;;
open Source_cached_effect_simulation;;
open Source_cached_proof_irrelevance;;
open Source_cached_fabrication;;
open Source_cached_bulk_leaf_simulation;;
open Source_cached_projection_reduction;;
open Source_fuel_run_composition;;
open Source_success_refinement;;
open Source_knot_fuel_monotone;;
open Source_refinement_inference;;
open Source_refinement_primitives;;
open Source_refinement_major;;
let SOURCE_INDEXED_IS_CTOR_APP = new_definition
 `source_indexedIsCtorApp fe e <=> match getAppFn e with EConst c us->
   (match source_indexedFind fe c with SOME(CICtor cv np nf)->T | _->F) | _->F`;;
let SOURCE_INDEXED_TOWER_SLOTS = new_definition
 `source_indexedTowerSlots fe tn nf <=>
   ALL(\j.~(source_indexedFindProj fe tn j=NONE))(source_indices nf)`;;
let SOURCE_INDEXED_AND_SLOTS = new_definition
 `source_indexedAndSlots fe ctor np us <=> ALL(\j.
   match source_indexedFindProj fe source_andName j with SOME entry->
    source_pe_ctor entry=ctor /\ source_pe_numparams entry=np /\
    source_pe_numfields entry=2 /\ source_entryFireOk entry us | NONE->F)(source_indices 2)`;;
let SOURCE_CACHED_PROJ_NODES = new_recursive_definition list_RECURSION
 `(!tn major.source_cachedProjNodes [] tn major=source_cachedPure []) /\
  (!i rest tn major.source_cachedProjNodes(CONS i rest)tn major=
   source_cachedBind(source_cachedPure(EProj tn i major))(\p.
    source_cachedBind(source_cachedProjNodes rest tn major)(\ps.source_cachedPure(CONS p ps))))`;;
let SOURCE_CACHED_MAJOR_AFTER = new_definition
 `source_cachedMajorAfter mode r fe d branch rl cvj cnP tn cvT caps major tm=match branch with
   SourceMajorK->(match getAppFn tm with EConst tn' us->
    if tn'=tn /\ LENGTH(cv_lparams cvj)=LENGTH us then
     if cnP<=LENGTH(getAppArgs tm) then source_cachedCheckedFabrication mode r d tm major
      (mkAppN(EConst(rr_ctor rl)us)(rule_take cnP(getAppArgs tm))) else source_cachedPure major
     else source_cachedPure major | _->source_cachedPure major)
  | SourceMajorEta->(match getAppFn tm with EConst tn' us->
    if tn'=tn /\ LENGTH(getAppArgs tm)=caps_etaParams caps /\ LENGTH us=LENGTH(cv_lparams cvT) /\
     source_capsNeverZero(cv_lparams cvT)us caps /\ ~MEM tn source_reservedBasisNames /\
     ~MEM(caps_etaCtor caps)source_reservedBasisNames /\ source_indexedTowerSlots fe tn(caps_etaFields caps) then
      source_cachedBind(source_cachedProjNodes(source_indices(caps_etaFields caps))tn major)(\projs.
       let fab=mkAppN(EConst(caps_etaCtor caps)us)(APPEND(getAppArgs tm)projs) in
       source_cachedPure(if source_scopeAllowed d fab major then fab else major))
    else source_cachedPure major | _->source_cachedPure major)
  | SourceMajorAnd->(match getAppFn tm with EConst tn' us->
    if tn'=tn /\ LENGTH(getAppArgs tm)=cnP /\ LENGTH(cv_lparams cvj)=LENGTH us /\
     source_indexedAndSlots fe(rr_ctor rl)cnP us then
      source_cachedBind(source_cachedProjNodes[0;1]tn major)(\projs.
       source_cachedCheckedFabrication mode r d tm major
        (mkAppN(EConst(rr_ctor rl)us)(APPEND(getAppArgs tm)projs)))
    else source_cachedPure major | _->source_cachedPure major)`;;
let SOURCE_CACHED_MAJOR_TYPED = new_definition
 `source_cachedMajorTyped mode r fe d branch rl cvj cnP tn cvT caps major=
   source_cachedBind(source_cachedCallIO r d major)(\tm.
    source_cachedBind(source_cachedCallWhnf r d tm)
     (source_cachedMajorAfter mode r fe d branch rl cvj cnP tn cvT caps major))`;;
let SOURCE_CACHED_MAJOR_TO_CTOR = new_definition
 `source_cachedMajorToCtor mode r fe d(recName:kname)rules major=
   if source_indexedIsCtorApp fe major then source_cachedPure major else
    match rules with [rl]->(match source_indexedFind fe(rr_ctor rl)with SOME(CICtor cvj cnP cnF)->
     (match getAppFn(source_piResult(cv_type cvj))with EConst tn tus->
      (match source_indexedFind fe tn with SOME(CIIndAll cvT caps)->
       if rr_k rl then source_cachedMajorTyped mode r fe d SourceMajorK rl cvj cnP tn cvT caps major else
       if rr_eta rl then source_cachedMajorTyped mode r fe d SourceMajorEta rl cvj cnP tn cvT caps major else
       if tn=source_andName then source_cachedMajorTyped mode r fe d SourceMajorAnd rl cvj cnP tn cvT caps major
       else source_cachedPure major | _->source_cachedPure major)
      | _->source_cachedPure major) | _->source_cachedPure major) | _->source_cachedPure major`;;
let SOURCE_CACHED_PREPARE_MAJOR = new_definition
 `source_cachedPrepareMajor mode r fe d recName rules major=if source_recRuleK rules then
   source_cachedBind(source_cachedMajorToCtor mode r fe d recName rules major)(\majorK.
    if source_indexedIsCtorApp fe majorK then source_cachedLitMajor r fe d majorK else source_cachedPure majorK)
  else source_cachedBind(if source_isStrLit major then source_cachedPure major
    else source_cachedMajorToCtor mode r fe d recName rules major)(\majorE.
    if source_indexedIsCtorApp fe majorE then source_cachedPure majorE else
     source_cachedBind(source_cachedCallWhnf r d majorE)(\major0.
      source_cachedBind(source_cachedLitMajor r fe d major0)
       (source_cachedMajorToCtor mode r fe d recName rules)))`;;
let SOURCE_CACHED_PROJ_NODES_EXACT = prove
 (`!is tn major.source_cachedProjNodes is tn major=
   source_cachedPure(MAP(\i.EProj tn i major)is)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_PROJ_NODES;SOURCE_CACHED_BIND;
   SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND;MAP]);;
let SOURCE_INDEXED_MAJOR_GUARDS_EQ = prove
 (`!fe env.(!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) ==>
   (!e.source_indexedIsCtorApp fe e=source_isCtorApp env e) /\
   (!tn nf.source_indexedTowerSlots fe tn nf=source_towerSlotsAll env tn nf) /\
   (!ctor np us.source_indexedAndSlots fe ctor np us=source_andRescueSlots env ctor np us)`,
  SIMP_TAC[SOURCE_INDEXED_IS_CTOR_APP;SOURCE_IS_CTOR_APP;SOURCE_INDEXED_TOWER_SLOTS;
    SOURCE_TOWER_SLOTS_ALL;SOURCE_INDEXED_AND_SLOTS;SOURCE_AND_RESCUE_SLOTS]);;
let SOURCE_CACHED_MAJOR_AFTER_SIMULATION = prove
 (`!mode env fe r d branch rl cvj cnP tn cvT caps major tm st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_frame d major /\ source_frame d tm /\
   source_cachedMajorAfter mode r fe d branch rl cvj cnP tn cvT caps major tm st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_majorAfter mode(source_pureKnot mode fuel)env d branch rl cvj cnP tn cvT caps major tm)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_cachedMajorAfter mode r fe d branch rl cvj cnP tn cvT caps major tm st=INR(value,next)` THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_MAJOR_AFTER;SOURCE_CACHED_PROJ_NODES_EXACT;SOURCE_CACHED_BIND;
    SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND;MAP;SOURCE_MAJOR_AFTER;SOURCE_ETA_FAB_ARGS;
    SOURCE_INDEXED_TOWER_SLOTS;SOURCE_TOWER_SLOTS_ALL;SOURCE_INDEXED_AND_SLOTS;SOURCE_AND_RESCUE_SLOTS] THEN
  STRUCT_CASES_TAC(ISPEC `branch:source_major_branch`(cases "source_major_branch")) THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn tm`(cases "kexpr")) THEN ASM_REWRITE_TAC[] THEN
  REPEAT(source_refinement_cond_tac THEN ASM_REWRITE_TAC[]) THEN
  DISCH_TAC THEN
  ASM_MESON_TAC[SOURCE_CACHED_CHECKED_FABRICATION_SIMULATION;SOURCE_FUEL_RUNS_PURE;
    SOURCE_SCOPE_ALLOWED_FRAME;injectivity "sum";PAIR_EQ]);;
let SOURCE_KNOT_MAJOR_AFTER_MONOTONE = prove
 (`!mode env d branch rl cvj cnP tn cvT caps major tm.source_fuelMonotone
   (\fuel.source_majorAfter mode(source_pureKnot mode fuel)env d branch rl cvj cnP tn cvT caps major tm)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MAJOR_AFTER] THEN
  STRUCT_CASES_TAC(ISPEC `branch:source_major_branch`(cases "source_major_branch")) THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn tm`(cases "kexpr")) THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  REPEAT(source_refinement_cond_tac THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_KNOT_FABRICATION_MONOTONE;SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_KNOT_MAJOR_TYPED_WITNESSES = prove
 (`!mode env d branch rl cvj cnP tn cvT caps major value.
   source_fuelRuns(\fuel.source_majorTyped mode(source_pureKnot mode fuel)env d
    branch rl cvj cnP tn cvT caps major)value <=>
   ?ty tm.source_fuelRuns(\fuel.source_call_inferio(source_pureKnot mode fuel)env d major)ty /\
    source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d ty)tm /\
    source_fuelRuns(\fuel.source_majorAfter mode(source_pureKnot mode fuel)env d
     branch rl cvj cnP tn cvT caps major tm)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MAJOR_TYPED] THEN
  SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_FUEL_MONOTONE_BIND;SOURCE_KNOT_PROOF_CALLS_MONOTONE;
   SOURCE_KNOT_MAJOR_AFTER_MONOTONE] THEN MESON_TAC[]);;
let SOURCE_CACHED_MAJOR_TYPED_SIMULATION = prove
 (`!mode env fe r d branch rl cvj cnP tn cvT caps major st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_frame d major /\
   source_cachedMajorTyped mode r fe d branch rl cvj cnP tn cvT caps major st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_majorTyped mode(source_pureKnot mode fuel)env d
    branch rl cvj cnP tn cvT caps major)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_MAJOR_TYPED;SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ty afterInfer tm afterWhnf.
   source_cachedCallIO r d major st=INR(ty,afterInfer) /\
   source_cachedCallWhnf r d ty afterInfer=INR(tm,afterWhnf) /\
   source_cachedMajorAfter mode r fe d branch rl cvj cnP tn cvT caps major tm afterWhnf=INR(value,next)`
   (X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `afterInfer:source_cached_state`
    (X_CHOOSE_THEN `tm:kexpr`(X_CHOOSE_THEN `afterWhnf:source_cached_state` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterInfer /\ source_frame d ty /\
   source_fuelRuns(\fuel.source_call_inferio(source_pureKnot mode fuel)env d major)ty`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_IO_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterWhnf /\ source_frame d tm /\
   source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d ty)tm`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_CACHED_MAJOR_AFTER_SIMULATION;SOURCE_KNOT_MAJOR_TYPED_WITNESSES]);;
let SOURCE_CACHED_MAJOR_TO_CTOR_SIMULATION = prove
 (`!mode env fe r d recName rules major st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_frame d major /\ source_cachedMajorToCtor mode r fe d recName rules major st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_majorToCtor mode(source_pureKnot mode fuel)env d recName rules major)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedIsCtorApp fe major=source_isCtorApp env major` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_MAJOR_GUARDS_EQ];ALL_TAC] THEN
  UNDISCH_TAC `source_cachedMajorToCtor mode r fe d recName rules major st=INR(value,next)` THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_MAJOR_TO_CTOR;GSYM SOURCE_MAJOR_CONVERSION_REFERENCE;SOURCE_MAJOR_CONVERSION] THEN
  REPEAT(FIRST[source_refinement_cond_tac;source_refinement_match_case_tac] THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE]) THEN
  DISCH_TAC THEN ASM_MESON_TAC[SOURCE_CACHED_MAJOR_TYPED_SIMULATION]);;
let SOURCE_KNOT_MAJOR_AND_LITERAL_MONOTONE = prove
 (`(!mode env d recName rules major.source_fuelMonotone
    (\fuel.source_majorToCtor mode(source_pureKnot mode fuel)env d recName rules major)) /\
   (!mode env d major.source_fuelMonotone
    (\fuel.source_litMajorToCtor(source_pureKnot mode fuel)env d major))`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_MAJOR_TO_CTOR_REFINES;SOURCE_LIT_MAJOR_REFINES;
    SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_CACHED_PREPARE_MAJOR_SIMULATION = prove
 (`!mode env fe r d recName rules major st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_frame d major /\ source_cachedPrepareMajor mode r fe d recName rules major st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_prepareMajor mode(source_pureKnot mode fuel)env d recName rules major)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!e.source_indexedIsCtorApp fe e=source_isCtorApp env e` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_MAJOR_GUARDS_EQ];ALL_TAC] THEN
  UNDISCH_TAC `source_cachedPrepareMajor mode r fe d recName rules major st=INR(value,next)` THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PREPARE_MAJOR;SOURCE_PREPARE_MAJOR] THEN
  ASM_CASES_TAC `source_recRuleK rules` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_FUEL_MONOTONE_BIND;SOURCE_KNOT_MAJOR_AND_LITERAL_MONOTONE;
    SOURCE_KNOT_PROOF_CALLS_MONOTONE;SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_RUNS_PURE] THEN
  REWRITE_TAC[SOURCE_CACHED_BIND_RUN] THEN REPEAT STRIP_TAC THEN
  REPEAT(source_refinement_cond_tac THEN ASM_REWRITE_TAC[]) THEN
  ASM_MESON_TAC[SOURCE_CACHED_MAJOR_TO_CTOR_SIMULATION;SOURCE_CACHED_MAJOR_LITERAL_SIMULATION;
    SOURCE_CACHED_WHNF_RUN_LOCAL;SOURCE_CACHED_PURE_RUN]);;
let source_cached_major_rescue_theorems=[
 "SOURCE_CACHED_PROJ_NODES_EXACT",SOURCE_CACHED_PROJ_NODES_EXACT;
 "SOURCE_INDEXED_MAJOR_GUARDS_EQ",SOURCE_INDEXED_MAJOR_GUARDS_EQ;
 "SOURCE_CACHED_MAJOR_AFTER_SIMULATION",SOURCE_CACHED_MAJOR_AFTER_SIMULATION;
 "SOURCE_KNOT_MAJOR_AFTER_MONOTONE",SOURCE_KNOT_MAJOR_AFTER_MONOTONE;
 "SOURCE_KNOT_MAJOR_TYPED_WITNESSES",SOURCE_KNOT_MAJOR_TYPED_WITNESSES;
 "SOURCE_CACHED_MAJOR_TYPED_SIMULATION",SOURCE_CACHED_MAJOR_TYPED_SIMULATION;
 "SOURCE_CACHED_MAJOR_TO_CTOR_SIMULATION",SOURCE_CACHED_MAJOR_TO_CTOR_SIMULATION;
 "SOURCE_KNOT_MAJOR_AND_LITERAL_MONOTONE",SOURCE_KNOT_MAJOR_AND_LITERAL_MONOTONE;
 "SOURCE_CACHED_PREPARE_MAJOR_SIMULATION",SOURCE_CACHED_PREPARE_MAJOR_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED MAJOR RESCUE VERIFIED] %s\n%!" name)source_cached_major_rescue_theorems;;
