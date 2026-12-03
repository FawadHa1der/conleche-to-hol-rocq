(* Installed.checkPending's ordered phase B at its restricted FEnv.
   The recursive record is still explicit: PENDING_FROM_RECURSIVE_CALLS
   is an induction composition, not the completed production capstone.
   In particular, it does not assert that an arbitrary record simulates
   coreKnotI. Common pure fuel is derived, never a monotonicity premise. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_quick;;
open Source_syntax;;
open Source_split_checks;;
open Source_declaration_checks;;
open Source_cached_calls;;
open Source_cached_call_composition;;
open Source_cached_effect_simulation;;
open Source_cached_inference_operations;;
open Source_cached_control;;
open Source_cached_install_guards;;
open Source_cached_guard_frames;;
open Source_cached_invariant;;
open Source_cached_memo_lanes;;
open Source_fuel_run_composition;;
let SOURCE_CACHED_PENDING_THM_GUARD = new_definition
 `source_cachedPendingThmGuard exclusive key fe kind cv value u=
   if kind=SourceSplitThm then
    source_cachedBind(source_cachedLift(source_liftFueled SourceUniverseMismatch(uc_equiv u LZero)))(\ok.
     source_cachedBind(source_cachedRequire ok SourceInvalid SourceUniverseMismatch)(\unused.
      source_cachedInstallValue exclusive key fe cv value))
   else source_cachedPure T`;;
let SOURCE_CACHED_PENDING_BODY = new_definition
 `source_cachedPendingBody r exclusive key fe kind cv value=
   source_cachedBind(source_cachedCallInfer r 0(cv_type cv))(\tty.
    source_cachedBind(source_cachedEnsureSort r 0 tty)(\u.
     source_cachedBind(source_cachedPendingThmGuard exclusive key fe kind cv value u)(\unused.
      source_cachedBind(source_cachedCallInfer r 0 value)(\ty.
       source_cachedBind(source_cachedCallDefeq r 0 ty(cv_type cv))(\ok.
        source_cachedRequire ok SourceInvalid SourceCoreReductionUnsupported)))))`;;
let SOURCE_CACHED_PENDING_FLUSHED = new_definition
 `source_cachedPendingFlushed r exclusive key fe kind cv value=
   source_cachedBind source_cachedFlush(\unused.
    source_cachedPendingBody r exclusive key fe kind cv value)`;;
let SOURCE_CACHED_PENDING_GUARD_RUN = prove
 (`!mode env exclusive key fe kind cv value u st unit next.
   source_cachedOK mode env st /\ (!name.source_indexedFind fe name=Env_find env name) /\
   source_cachedPendingThmGuard exclusive key fe kind cv value u st=INR(unit,next) ==>
   unit=T /\ next=st /\ source_cachedOK mode env next /\
   (kind=SourceSplitThm ==> uc_equiv u LZero=SOME T /\
    source_splitInstallValue env cv value=INR T /\ source_frame 0 value)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_PENDING_THM_GUARD] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_CACHED_BIND_RUN;
   SOURCE_CACHED_LIFT_RUN;SOURCE_CACHED_REQUIRE_RUN] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[SOURCE_LIFT_FUELED_TRUE;
   SOURCE_CACHED_VALUE_REFINEMENT;SOURCE_CACHED_LIFT_RUN;SOURCE_SPLIT_VALUE_RUN;
   SOURCE_CACHED_PURE_VALUE_FRAME]);;
let SOURCE_CACHED_PENDING_RUN = prove
 (`!r exclusive key fe kind cv value st unit next.
   source_cachedPendingBody r exclusive key fe kind cv value st=INR(unit,next) <=>
   unit=T /\ ?tty u ty s1 s2 s3 s4.
    source_cachedCallInfer r 0(cv_type cv)st=INR(tty,s1) /\
    source_cachedEnsureSort r 0 tty s1=INR(u,s2) /\
    source_cachedPendingThmGuard exclusive key fe kind cv value u s2=INR(T,s3) /\
    source_cachedCallInfer r 0 value s3=INR(ty,s4) /\
    source_cachedCallDefeq r 0 ty(cv_type cv)s4=INR(T,next)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_PENDING_BODY;SOURCE_CACHED_BIND_RUN;
   SOURCE_CACHED_REQUIRE_RUN] THEN
  SUBGOAL_THEN `!u s unit next. source_cachedPendingThmGuard exclusive key fe kind cv value u s=
    INR(unit,next) ==> unit=T` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_PENDING_THM_GUARD] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_CACHED_BIND_RUN;
     SOURCE_CACHED_REQUIRE_RUN;SOURCE_CACHED_INSTALL_VALUE;SOURCE_CACHED_LIFT_RUN;
     SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN] THEN MESON_TAC[];
    ASM_MESON_TAC[]]);;
let SOURCE_PENDING_COMMON_FUEL = prove
 (`!mode env cv value tty u ty.
   source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env 0(cv_type cv))tty /\
   source_fuelRuns(\fuel.source_ensureSort(source_pureKnot mode fuel)env 0 tty)u /\
   source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env 0 value)ty /\
   source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env 0 ty(cv_type cv))T ==>
   ?fuel. source_call_infer(source_pureKnot mode fuel)env 0(cv_type cv)=INR tty /\
    source_ensureSort(source_pureKnot mode fuel)env 0 tty=INR u /\
    source_call_infer(source_pureKnot mode fuel)env 0 value=INR ty /\
    source_call_defeq(source_pureKnot mode fuel)env 0 ty(cv_type cv)=INR T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FUEL_RUNS] THEN
  DISCH_THEN(CONJUNCTS_THEN2(X_CHOOSE_TAC `f1:num`)
   (CONJUNCTS_THEN2(X_CHOOSE_TAC `f2:num`)
    (CONJUNCTS_THEN2(X_CHOOSE_TAC `f3:num`)(X_CHOOSE_TAC `f4:num`)))) THEN
  EXISTS_TAC `f1+f2+f3+f4:num` THEN
  MP_TAC(SPECL[`SourceMemoInfer`;`mode:source_mode`;`env:kenv`;`0`;`cv_type cv`]
    SOURCE_KNOT_UNARY_FAMILY_MONOTONE) THEN
  MP_TAC(SPECL[`SourceMemoInfer`;`mode:source_mode`;`env:kenv`;`0`;`value:kexpr`]
    SOURCE_KNOT_UNARY_FAMILY_MONOTONE) THEN
  MP_TAC(SPECL[`mode:source_mode`;`env:kenv`;`0`;`tty:kexpr`] SOURCE_KNOT_SORT_FAMILY_MONOTONE) THEN
  MP_TAC(SPECL[`mode:source_mode`;`env:kenv`;`0`;`ty:kexpr`;`cv_type cv`]
    SOURCE_KNOT_BINARY_FAMILY_MONOTONE) THEN
  REWRITE_TAC[SOURCE_FUEL_MONOTONE;SOURCE_CACHED_UNARY_PURE] THEN
  MESON_TAC[ARITH_RULE `f1<=f1+f2+f3+f4`;ARITH_RULE `f2<=f1+f2+f3+f4`;
    ARITH_RULE `f3<=f1+f2+f3+f4`;ARITH_RULE `f4<=f1+f2+f3+f4`]);;
let SOURCE_CACHED_PENDING_FROM_RECURSIVE_CALLS = prove
 (`!mode env r exclusive key fe kind cv value st unit next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\
   source_cachedOK mode env st /\ (!name.source_indexedFind fe name=Env_find env name) /\
   source_splitInstallHeader env cv=INR T /\
   (~(kind=SourceSplitThm) ==> source_splitInstallValue env cv value=INR T) /\
   source_cachedPendingBody r exclusive key fe kind cv value st=INR(unit,next) ==>
   unit=T /\ source_cachedOK mode env next /\
   ?fuel. source_splitCheckGroup(source_pureKnot mode fuel)env(SourceSplitGroup kind cv value)=INR T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_PENDING_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame 0(cv_type cv)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_PURE_HEADER_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s1 /\ source_frame 0 tty /\
    source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env 0(cv_type cv))tty`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s2 /\
    source_fuelRuns(\fuel.source_ensureSort(source_pureKnot mode fuel)env 0 tty)u`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_SORT_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s3 /\ source_frame 0 value /\
    (kind=SourceSplitThm ==> uc_equiv u LZero=SOME T /\ source_splitInstallValue env cv value=INR T)`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_PENDING_GUARD_RUN;SOURCE_CACHED_PURE_VALUE_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s4 /\ source_frame 0 ty /\
    source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env 0 value)ty`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
    source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env 0 ty(cv_type cv))T`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_CALLS_SIM;SOURCE_CACHED_RESULT_SIM];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?fuel. source_call_infer(source_pureKnot mode fuel)env 0(cv_type cv)=INR tty /\
    source_ensureSort(source_pureKnot mode fuel)env 0 tty=INR u /\
    source_call_infer(source_pureKnot mode fuel)env 0 value=INR ty /\
    source_call_defeq(source_pureKnot mode fuel)env 0 ty(cv_type cv)=INR T`
    (X_CHOOSE_TAC `fuel:num`) THENL [ASM_MESON_TAC[SOURCE_PENDING_COMMON_FUEL];ALL_TAC] THEN
  EXISTS_TAC `fuel:num` THEN REWRITE_TAC[SOURCE_SPLIT_GROUP_RUN] THEN ASM_MESON_TAC[]);;
let SOURCE_CACHED_PENDING_FLUSH_FROM_RECURSIVE_CALLS = prove
 (`!mode env r exclusive key fe kind cv value st unit next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\
   source_cachedResidue st /\ (!name.source_indexedFind fe name=Env_find env name) /\
   source_splitInstallHeader env cv=INR T /\
   (~(kind=SourceSplitThm) ==> source_splitInstallValue env cv value=INR T) /\
   source_cachedPendingFlushed r exclusive key fe kind cv value st=INR(unit,next) ==>
   unit=T /\ source_cachedOK mode env next /\ source_cachedResidue next /\
   ?fuel. source_splitCheckGroup(source_pureKnot mode fuel)env(SourceSplitGroup kind cv value)=INR T`,
  REWRITE_TAC[SOURCE_CACHED_PENDING_FLUSHED;SOURCE_CACHED_BIND;SOURCE_CACHED_FLUSH_RUN;
    SOURCE_BIND_INR;FST;SND] THEN
  MESON_TAC[SOURCE_CACHED_PENDING_FROM_RECURSIVE_CALLS;SOURCE_CACHED_FLUSH_OK;
    SOURCE_CACHED_OK_RESIDUE]);;
let source_cached_pending_composition_theorems=[
 "SOURCE_CACHED_PENDING_GUARD_RUN",SOURCE_CACHED_PENDING_GUARD_RUN;
 "SOURCE_CACHED_PENDING_RUN",SOURCE_CACHED_PENDING_RUN;
 "SOURCE_PENDING_COMMON_FUEL",SOURCE_PENDING_COMMON_FUEL;
 "SOURCE_CACHED_PENDING_FROM_RECURSIVE_CALLS",SOURCE_CACHED_PENDING_FROM_RECURSIVE_CALLS;
 "SOURCE_CACHED_PENDING_FLUSH_FROM_RECURSIVE_CALLS",SOURCE_CACHED_PENDING_FLUSH_FROM_RECURSIVE_CALLS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED PENDING COMPOSITION VERIFIED] %s\n%!" name)source_cached_pending_composition_theorems;;
