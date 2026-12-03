(* CoreC literal preparation and projection reduction through FEnv.
   String preparation retains recursive whnf effects. The selector reads
   actual indexed metadata, all source guards, and the syntactic certificate. *)
open Con_leche;;
open Source_inference;;
open Source_syntax;;
open Source_frame;;
open Source_constants;;
open Source_literal_ops;;
open Source_literal_sound;;
open Source_whnf_core;;
open Source_projection_select;;
open Source_indexed_env;;
open Source_indexed_literal_guards;;
open Source_cached_calls;;
open Source_cached_effect_simulation;;
open Source_cached_bulk_leaf_simulation;;
open Source_fuel_run_composition;;
open Source_refinement_inference;;
let SOURCE_CACHED_LIT_MAJOR = new_definition
 `source_cachedLitMajor r fe d e=match e with
   ELit(LitStr s)->if source_indexedStrSupported fe then
    source_cachedCallWhnf r d(strLitToConstructor s) else source_cachedPure e
  | ELit(LitNat n)->source_cachedPure
     (if source_indexedNatSupported fe then natLitToConstructor n else e)
  | _->source_cachedPure e`;;
let SOURCE_CACHED_PROJ_LIT = new_definition
 `source_cachedProjLit r fe d e=match e with
   ELit(LitStr s)->if source_indexedStrSupported fe then
    source_cachedCallWhnf r d(strLitToConstructor s) else source_cachedPure e
  | _->source_cachedPure e`;;
let SOURCE_INDEXED_PROJ_CERT = new_definition
 `source_indexedProjCert fe c args <=> match source_indexedFind fe c with
   SOME(CICtor cv np nf)->~(source_peelPis(LENGTH args)(cv_type cv)=NONE) | _->F`;;
let SOURCE_INDEXED_PROJ_CERT_AT = new_definition
 `source_indexedProjCertAt fe verified c args <=> if verified then source_indexedProjCert fe c args else T`;;
let SOURCE_INDEXED_PROJECTION_SELECT = new_definition
 `source_indexedProjectionSelect mode fe sn i c=match source_indexedFindProj fe sn i with
   SOME entry->(match getAppFn c with EConst k us->
    let args=getAppArgs c in
    if k=source_pe_ctor entry /\ i<source_pe_numfields entry /\
     LENGTH args=source_pe_numparams entry+source_pe_numfields entry /\
     LENGTH us=LENGTH(source_pe_levelparams entry) /\ source_entryFireOk entry us then
      if source_indexedProjCertAt fe(source_verifiedChecks mode)k args then
       SOME(source_nth(source_pe_numparams entry+i)args) else NONE
    else NONE | _->NONE) | NONE->NONE`;;
let SOURCE_CACHED_REDUCE_PROJECTION = new_definition
 `source_cachedReduceProjection mode r fe d sn i c=
   source_cachedBind(source_cachedProjLit r fe d c)
    (\prepared.source_cachedPure(source_indexedProjectionSelect mode fe sn i prepared))`;;
let SOURCE_INDEXED_PROJ_CERT_EQ = prove
 (`!fe env verified c args.(!name.source_indexedFind fe name=Env_find env name) ==>
   (source_indexedProjCertAt fe verified c args <=> source_projCertAt env verified c args)`,
  SIMP_TAC[SOURCE_INDEXED_PROJ_CERT_AT;SOURCE_PROJ_CERT_AT;SOURCE_INDEXED_PROJ_CERT;SOURCE_PROJ_CERT]);;
let SOURCE_INDEXED_PROJECTION_SELECT_EQ = prove
 (`!mode fe env sn i c.(!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) ==>
   source_indexedProjectionSelect mode fe sn i c=source_projectionSelect mode env sn i c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_PROJECTION_SELECT;SOURCE_PROJECTION_SELECT;SOURCE_INDEXED_PROJ_CERT_EQ]);;
let SOURCE_CACHED_PROJ_LITERAL_SIMULATION = prove
 (`!e mode env fe r d st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\ source_frame d e /\
   source_cachedProjLit r fe d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_projLitToCtor(source_pureKnot mode fuel)env d e)value`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedStrSupported fe=source_strLitSupported env` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_STR_SUPPORTED_EQ];ALL_TAC] THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PROJ_LIT]) THEN REWRITE_TAC[SOURCE_PROJ_LIT_TO_CTOR] THEN
  REPEAT(source_refinement_match_case_tac THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(ASM_REWRITE_RULE[])) THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[])) THEN
  ASM_MESON_TAC[SOURCE_CACHED_WHNF_RUN_LOCAL;SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE;
    SOURCE_STR_CTOR_CLOSED;SOURCE_CLOSED_FRAME]);;
let SOURCE_CACHED_MAJOR_LITERAL_SIMULATION = prove
 (`!e mode env fe r d st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\ source_frame d e /\
   source_cachedLitMajor r fe d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_litMajorToCtor(source_pureKnot mode fuel)env d e)value`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedStrSupported fe=source_strLitSupported env /\
    source_indexedNatSupported fe=source_natLitSupported env` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_STR_SUPPORTED_EQ;SOURCE_INDEXED_NAT_SUPPORTED_EQ];ALL_TAC] THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_LIT_MAJOR]) THEN
  REWRITE_TAC[SOURCE_LIT_MAJOR_TO_CTOR;SOURCE_MAJOR_LITERAL;SOURCE_LIT_TO_CTOR_IF_NAT] THEN
  REPEAT(source_refinement_match_case_tac THEN
    ASM_REWRITE_TAC[SOURCE_MAJOR_LITERAL;SOURCE_LIT_TO_CTOR_IF_NAT] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[])) THEN
  REPEAT(source_refinement_cond_tac THEN ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[])) THEN
  ASM_MESON_TAC[SOURCE_CACHED_WHNF_RUN_LOCAL;SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE;
    SOURCE_STR_CTOR_CLOSED;SOURCE_NAT_CTOR_CLOSED;SOURCE_CLOSED_FRAME]);;
let SOURCE_CACHED_PROJECTION_SIMULATION = prove
 (`!mode env fe r d sn i c st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_frame d c /\ source_cachedReduceProjection mode r fe d sn i c st=INR(value,next) ==>
   source_cachedOK mode env next /\
   (?prepared.source_frame d prepared /\ value=source_projectionSelect mode env sn i prepared) /\
   source_fuelRuns(\fuel.source_reduceProjCore mode(source_pureKnot mode fuel)env d sn i c)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_REDUCE_PROJECTION;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?prepared.source_cachedProjLit r fe d c st=INR(prepared,next) /\
    value=source_indexedProjectionSelect mode fe sn i prepared`
    (X_CHOOSE_THEN `prepared:kexpr` STRIP_ASSUME_TAC) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ source_frame d prepared /\
    source_fuelRuns(\fuel.source_projLitToCtor(source_pureKnot mode fuel)env d c)prepared`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_PROJ_LITERAL_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `value=source_projectionSelect mode env sn i prepared` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_PROJECTION_SELECT_EQ];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `source_fuelRuns(\fuel.source_projLitToCtor(source_pureKnot mode fuel)env d c)prepared` THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN EXISTS_TAC `fuel:num` THEN
  ASM_REWRITE_TAC[SOURCE_PROJECTION_SELECT_REFERENCE;SOURCE_BIND_INR]);;
let SOURCE_CACHED_PROJECTION_OUTPUT_FRAME = prove
 (`!mode env fe r d sn i c st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_frame d c /\ source_cachedReduceProjection mode r fe d sn i c st=INR(SOME value,next) ==>
   source_cachedOK mode env next /\ source_frame d value`,
  MESON_TAC[SOURCE_CACHED_PROJECTION_SIMULATION;SOURCE_PROJECTION_SELECT_FRAME]);;
let source_cached_projection_reduction_theorems=[
 "SOURCE_INDEXED_PROJ_CERT_EQ",SOURCE_INDEXED_PROJ_CERT_EQ;
 "SOURCE_INDEXED_PROJECTION_SELECT_EQ",SOURCE_INDEXED_PROJECTION_SELECT_EQ;
 "SOURCE_CACHED_PROJ_LITERAL_SIMULATION",SOURCE_CACHED_PROJ_LITERAL_SIMULATION;
 "SOURCE_CACHED_MAJOR_LITERAL_SIMULATION",SOURCE_CACHED_MAJOR_LITERAL_SIMULATION;
 "SOURCE_CACHED_PROJECTION_SIMULATION",SOURCE_CACHED_PROJECTION_SIMULATION;
 "SOURCE_CACHED_PROJECTION_OUTPUT_FRAME",SOURCE_CACHED_PROJECTION_OUTPUT_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED PROJECTION REDUCTION VERIFIED] %s\n%!" name)source_cached_projection_reduction_theorems;;
