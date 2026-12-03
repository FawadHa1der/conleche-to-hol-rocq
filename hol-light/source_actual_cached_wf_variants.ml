(* Ordered div/mod pin attempts. A failed Boolean attempt continues with
   its updated cache; a thrown error never enters the following variant.
   Stored declaration reads use the overlay, and core calls use fe. *)
open Con_leche;;
open Source_actual_cached_knot;;
open Source_actual_cached_wf_types;;
open Source_actual_cached_wf_certificates;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_cached_comparison_lists;;
open Source_cached_bulk_step_joins;;
open Source_cached_invariant;;
open Source_cached_inference_operations;;
open Source_fuel_run_composition;;
open Source_nat_wf_checks;;
open Source_nat_wf_pins;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ACTUAL_CACHED_WF_PIN_AT = new_definition
 `source_actualCachedWfPinAt fuel mode fe c value ps=
   source_cachedBind(source_actualCachedTypePins(source_divModTypePins ps c)fuel mode fe)(\okTypes.
   if okTypes then
    source_cachedBind(source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)0
      value(source_divModDeclPin ps c))(\okPin.
    if okPin then source_actualCachedWfCertificates(source_divModCertStmts c)fuel mode fe c value
      (source_divModCertProofs ps c) else source_cachedPure F)
   else source_cachedPure F)`;;
let SOURCE_ORIGINAL_WF_PIN_AT_MONOTONE = prove
 (`!mode env c value ps.source_fuelMonotone
   (\fuel.source_checkDivModPinAt(source_pureKnot mode fuel)env c value ps)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WF_CHECK_AT] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_ORIGINAL_TYPE_PINS_MONOTONE];ALL_TAC] THEN
  X_GEN_TAC `okTypes:bool` THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN CONJ_TAC THENL
   [MESON_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE];ALL_TAC] THEN
  X_GEN_TAC `okPin:bool` THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE;SOURCE_ORIGINAL_WF_CERTIFICATES_MONOTONE]);;
let SOURCE_ACTUAL_CACHED_WF_PIN_AT_SIMULATION = prove
 (`!fuel mode env fe c value ps st answer next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   MEM c source_natWfNames /\ source_frame 0 value /\ source_indexedDivModPinGuard ps fe c /\
   source_cachedOK mode env st /\ source_actualCachedWfPinAt fuel mode fe c value ps st=INR(answer,next) ==>
   source_cachedOK mode env next /\ source_fuelRuns
    (\f.source_checkDivModPinAt(source_pureKnot mode f)env c value ps)answer`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?okTypes s1.
   source_actualCachedTypePins(source_divModTypePins ps c)fuel mode fe st=INR(okTypes,s1) /\
   (if okTypes then
    source_cachedBind(source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)0
      value(source_divModDeclPin ps c))(\okPin.
    if okPin then source_actualCachedWfCertificates(source_divModCertStmts c)fuel mode fe c value
      (source_divModCertProofs ps c) else source_cachedPure F)
    else source_cachedPure F)s1=INR(answer,next)`
   (X_CHOOSE_THEN `okTypes:bool`(X_CHOOSE_THEN `s1:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_WF_PIN_AT;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s1 /\ source_fuelRuns
   (\f.source_checkTypePins(source_pureKnot mode f)env(source_divModTypePins ps c))okTypes`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_GUARDED_TYPE_PINS];ALL_TAC] THEN
  ASM_CASES_TAC `okTypes:bool` THENL
   [ALL_TAC;
    SUBGOAL_THEN `answer=F /\ next=s1` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CACHED_PURE_RUN];
      ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_WF_CHECK_AT;SOURCE_BIND_SUCCESS] THEN
      ASM_MESON_TAC[SOURCE_FUEL_RUNS]]] THEN
  SUBGOAL_THEN `?okPin s2.
   source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)0 value(source_divModDeclPin ps c)s1=INR(okPin,s2) /\
   (if okPin then source_actualCachedWfCertificates(source_divModCertStmts c)fuel mode fe c value
     (source_divModCertProofs ps c) else source_cachedPure F)s2=INR(answer,next)`
   (X_CHOOSE_THEN `okPin:bool`(X_CHOOSE_THEN `s2:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s2 /\ source_fuelRuns
   (\f.source_call_defeq(source_pureKnot mode f)env 0 value(source_divModDeclPin ps c))okPin`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_WF_PIN_FRAMES;SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;
      SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
  ASM_CASES_TAC `okPin:bool` THENL
   [SUBGOAL_THEN `source_cachedOK mode env next /\ source_fuelRuns
     (\f.source_checkDivModCerts(source_pureKnot mode f)env c value
      (source_divModCertStmts c)(source_divModCertProofs ps c))answer` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_WF_SELECTED_CERTIFICATES];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `?f.
     source_checkTypePins(source_pureKnot mode f)env(source_divModTypePins ps c)=INR T /\
     source_call_defeq(source_pureKnot mode f)env 0 value(source_divModDeclPin ps c)=INR T /\
     source_checkDivModCerts(source_pureKnot mode f)env c value
      (source_divModCertStmts c)(source_divModCertProofs ps c)=INR answer` MP_TAC THENL
     [MATCH_MP_TAC SOURCE_FUEL_RUNS_THREE THEN
      ASM_MESON_TAC[SOURCE_ORIGINAL_TYPE_PINS_MONOTONE;SOURCE_KNOT_BINARY_FAMILY_MONOTONE;
       SOURCE_ORIGINAL_WF_CERTIFICATES_MONOTONE];
      REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_WF_CHECK_AT;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]];
    SUBGOAL_THEN `answer=F /\ next=s2` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `?f.
     source_checkTypePins(source_pureKnot mode f)env(source_divModTypePins ps c)=INR T /\
     source_call_defeq(source_pureKnot mode f)env 0 value(source_divModDeclPin ps c)=INR F` MP_TAC THENL
     [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
      ASM_MESON_TAC[SOURCE_ORIGINAL_TYPE_PINS_MONOTONE;SOURCE_KNOT_BINARY_FAMILY_MONOTONE];
      REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_WF_CHECK_AT;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]]]);;
let SOURCE_ACTUAL_CACHED_WF_PIN_LOOP = new_recursive_definition list_RECURSION
 `(!fuel mode fe c value.source_actualCachedWfPinLoop [] fuel mode fe c value=
    source_cachedThrow(MK_source_error SourceUnsupported SourceNativeNatUnsupported)) /\
  (!ps rest fuel mode fe c value.source_actualCachedWfPinLoop(CONS ps rest)fuel mode fe c value=
   if source_indexedDivModPinGuard ps fe c /\ source_indexedDivModCertsGuard ps fe c value then
    source_cachedBind(source_actualCachedWfPinAt fuel mode fe c value ps)(\ok.
     if ok then source_cachedPure T else source_actualCachedWfPinLoop rest fuel mode fe c value)
   else source_actualCachedWfPinLoop rest fuel mode fe c value)`;;
let SOURCE_ORIGINAL_WF_PIN_LOOP_MONOTONE = prove
 (`!pins mode env c value.source_fuelMonotone
   (\fuel.source_checkDivModPinLoop(source_pureKnot mode fuel)env c value pins)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_WF_CHECK_LOOP;SOURCE_FAIL;SOURCE_FUEL_MONOTONE_THROW];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_WF_CHECK_LOOP] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_WF_PIN_AT_MONOTONE] THEN
  X_GEN_TAC `ok:bool` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_WF_PIN_LOOP_SIMULATION = prove
 (`!pins fuel mode env fe c value st answer next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   MEM c source_natWfNames /\ source_frame 0 value /\ source_cachedOK mode env st /\
   source_actualCachedWfPinLoop pins fuel mode fe c value st=INR(answer,next) ==>
   answer=T /\ source_cachedOK mode env next /\ source_fuelRuns
    (\f.source_checkDivModPinLoop(source_pureKnot mode f)env c value pins)T`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_WF_PIN_LOOP;SOURCE_CACHED_THROW;distinctness "sum"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedDivModPinGuard h fe c=source_divModPinGuard h env c /\
   source_indexedDivModCertsGuard h fe c value=source_divModCertsGuard h env c value`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_WF_GUARDS];ALL_TAC] THEN
  ASM_CASES_TAC `source_indexedDivModPinGuard h fe c /\ source_indexedDivModCertsGuard h fe c value` THENL
   [ALL_TAC;
    SUBGOAL_THEN `source_actualCachedWfPinLoop t fuel mode fe c value st=INR(answer,next)`
     ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_WF_PIN_LOOP];ALL_TAC] THEN
    SUBGOAL_THEN `answer=T /\ source_cachedOK mode env next /\ source_fuelRuns
     (\f.source_checkDivModPinLoop(source_pureKnot mode f)env c value t)T`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_WF_CHECK_LOOP] THEN ASM_MESON_TAC[SOURCE_FUEL_RUNS]] THEN
  SUBGOAL_THEN `?ok middle.source_actualCachedWfPinAt fuel mode fe c value h st=INR(ok,middle) /\
   (if ok then source_cachedPure T else source_actualCachedWfPinLoop t fuel mode fe c value)middle=INR(answer,next)`
   (X_CHOOSE_THEN `ok:bool`(X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_WF_PIN_LOOP;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\ source_fuelRuns
   (\f.source_checkDivModPinAt(source_pureKnot mode f)env c value h)ok`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_WF_PIN_AT_SIMULATION];ALL_TAC] THEN
  ASM_CASES_TAC `ok:bool` THENL
   [SUBGOAL_THEN `answer=T /\ next=middle` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_WF_CHECK_LOOP;SOURCE_BIND_SUCCESS] THEN
    ASM_MESON_TAC[SOURCE_FUEL_RUNS];
    SUBGOAL_THEN `answer=T /\ source_cachedOK mode env next /\ source_fuelRuns
     (\f.source_checkDivModPinLoop(source_pureKnot mode f)env c value t)T`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `?f.source_checkDivModPinAt(source_pureKnot mode f)env c value h=INR F /\
     source_checkDivModPinLoop(source_pureKnot mode f)env c value t=INR T` MP_TAC THENL
     [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
      ASM_MESON_TAC[SOURCE_ORIGINAL_WF_PIN_AT_MONOTONE;SOURCE_ORIGINAL_WF_PIN_LOOP_MONOTONE];
      ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_WF_CHECK_LOOP;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]]]);;
let SOURCE_ACTUAL_CACHED_WF_PIN_LOOP_ERROR = prove
 (`!ps rest fuel mode fe c value st err.
   source_indexedDivModPinGuard ps fe c /\ source_indexedDivModCertsGuard ps fe c value /\
   source_actualCachedWfPinAt fuel mode fe c value ps st=INL err ==>
   source_actualCachedWfPinLoop(CONS ps rest)fuel mode fe c value st=INL err`,
  SIMP_TAC[SOURCE_ACTUAL_CACHED_WF_PIN_LOOP;SOURCE_CACHED_BIND;SOURCE_BIND_INL]);;
let SOURCE_ACTUAL_CACHED_WF_PIN = new_definition
 `source_actualCachedWfPin fuel mode pins fe fe2 c=
   if source_indexedDivModEnvGuard fe2 c then
    match source_indexedFind fe2 c with
     SOME(CIDefn cv value hint) -> source_actualCachedWfPinLoop pins fuel mode fe c value
    | _ -> source_cachedThrow(MK_source_error SourceInternal SourceNativeNatUnsupported)
   else source_cachedThrow(MK_source_error SourceUnsupported SourceNativeNatUnsupported)`;;
let SOURCE_ACTUAL_CACHED_WF_PIN_SIMULATION = prove
 (`!fuel mode pins env env2 fe fe2 c cv value hint st answer next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   (!name.source_indexedFind fe2 name=Env_find env2 name) /\
   MEM c source_natWfNames /\ source_frame 0 value /\
   source_indexedFind fe2 c=SOME(CIDefn cv value hint) /\ source_cachedOK mode env st /\
   source_actualCachedWfPin fuel mode pins fe fe2 c st=INR(answer,next) ==>
   answer=T /\ source_cachedOK mode env next /\ source_fuelRuns
    (\f.source_checkDivModPin(source_pureKnot mode f)pins env env2 c)T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedDivModEnvGuard fe2 c /\
   source_actualCachedWfPinLoop pins fuel mode fe c value st=INR(answer,next)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_WF_PIN;SOURCE_CACHED_THROW;distinctness "sum"];ALL_TAC] THEN
  SUBGOAL_THEN `answer=T /\ source_cachedOK mode env next /\ source_fuelRuns
   (\f.source_checkDivModPinLoop(source_pureKnot mode f)env c value pins)T` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_WF_PIN_LOOP_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_divModEnvGuard env2 c /\ Env_find env2 c=SOME(CIDefn cv value hint)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_WF_GUARDS];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_WF_CHECK_PIN] THEN ASM_MESON_TAC[SOURCE_FUEL_RUNS]);;
let source_actual_cached_wf_variants_theorems=[
 "SOURCE_ORIGINAL_WF_PIN_AT_MONOTONE",SOURCE_ORIGINAL_WF_PIN_AT_MONOTONE;
 "SOURCE_ACTUAL_CACHED_WF_PIN_AT_SIMULATION",SOURCE_ACTUAL_CACHED_WF_PIN_AT_SIMULATION;
 "SOURCE_ORIGINAL_WF_PIN_LOOP_MONOTONE",SOURCE_ORIGINAL_WF_PIN_LOOP_MONOTONE;
 "SOURCE_ACTUAL_CACHED_WF_PIN_LOOP_SIMULATION",SOURCE_ACTUAL_CACHED_WF_PIN_LOOP_SIMULATION;
 "SOURCE_ACTUAL_CACHED_WF_PIN_LOOP_ERROR",SOURCE_ACTUAL_CACHED_WF_PIN_LOOP_ERROR;
 "SOURCE_ACTUAL_CACHED_WF_PIN_SIMULATION",SOURCE_ACTUAL_CACHED_WF_PIN_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED WF VARIANTS VERIFIED] %s\n%!" name)source_actual_cached_wf_variants_theorems;;
