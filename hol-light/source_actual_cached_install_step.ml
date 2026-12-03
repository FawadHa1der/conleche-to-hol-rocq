(* Installed.installStepC and installDeclStep at the concrete six-slot
   checker. The separable arm is the existing literal guard/install
   computation; NONE selects the complete ordinary checker. The tagged
   driver always starts that computation from the empty memo state. *)
open Con_leche;;
open Source_actual_cached_decl_dispatch;;
open Source_cached_separable_install;;
open Source_cached_install_guards;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_cached_invariant;;
open Source_indexed_env;;
open Source_fueled_scopes;;
open Source_split_install;;
open Source_split_trace;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ACTUAL_CACHED_INSTALL_STEP = new_definition
 `source_actualCachedInstallStep fuel mode exclusive key pins i fe pending decl st=
   match source_cachedTrySeparable exclusive key i fe pending decl st with
    SOME result -> result
    | NONE -> source_cachedBind
      (source_actualCachedCheckDeclStep fuel mode exclusive key pins fe decl)
      (\out.source_cachedPure(out,pending))st`;;
let SOURCE_CACHED_ORDINARY_SPLIT_SELECT = prove
 (`!decl exclusive key i fe pending st r pins before.
   source_cachedTrySeparable exclusive key i fe pending decl st=NONE ==>
   source_splitInstallStep r pins i before pending decl=
    source_bind(source_checkFullDecl r pins before decl)(\out.INR(out,pending))`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CACHED_TRY_SEPARABLE;SOURCE_SPLIT_INSTALL_STEP] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"]));;
let SOURCE_ACTUAL_CACHED_INSTALL_STEP_SIMULATION = prove
 (`!fuel mode exclusive key pins i before pending decl st out pending' next.
   source_fueledPrefixShape before /\ source_cachedResidue st /\
   source_actualCachedInstallStep fuel mode exclusive key pins i(source_indexedMake before)pending decl st=
    INR((out,pending'),next) ==>
   out=source_indexedMake(source_indexedEnv out) /\ source_cachedResidue next /\
   ?originalFuel.source_splitInstallStep(source_pureKnot mode originalFuel)pins i before pending decl=
    INR(source_indexedEnv out,pending')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRUCT_CASES_TAC(ISPEC
   `source_cachedTrySeparable exclusive key i(source_indexedMake before)pending decl st`
    (cases "option")) THENL
   [SUBGOAL_THEN `pending'=pending /\
     source_actualCachedCheckDeclStep fuel mode exclusive key pins(source_indexedMake before)decl st=
      INR(out,next)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_INSTALL_STEP;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
    SUBGOAL_THEN `source_cachedResidue next /\ out=source_indexedMake(source_indexedEnv out) /\
     source_fueledPrefixShape(source_indexedEnv out) /\
     ?f.source_checkFullDecl(source_pureKnot mode f)pins before decl=INR(source_indexedEnv out)`
      (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_TAC `f:num`)))) THENL
     [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_DECL_STEP_SIMULATION];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `f:num` THEN
    ASM_MESON_TAC[SOURCE_CACHED_ORDINARY_SPLIT_SELECT;SOURCE_BIND_INR];
    SUBGOAL_THEN
     `source_cachedTrySeparable exclusive key i(source_indexedMake before)pending decl st=
       SOME(INR((out,pending'),next))` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_INSTALL_STEP];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_CACHED_SEPARABLE_FUEL_WITNESS]]);;
let SOURCE_CACHED_SEPARABLE_PENDING = prove
 (`!decl exclusive key i fe pending st out pending' next.
   source_cachedTrySeparable exclusive key i fe pending decl st=SOME(INR((out,pending'),next)) ==>
   source_splitPendingExtends pending pending'`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CACHED_TRY_SEPARABLE] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"]) THEN
  REWRITE_TAC[injectivity "option";SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ;
    SOURCE_CACHED_PENDING_RECORD] THEN
  MESON_TAC[SOURCE_SPLIT_PENDING_APPEND]);;
let SOURCE_ACTUAL_CACHED_INSTALL_STEP_PENDING = prove
 (`!fuel mode exclusive key pins i fe pending decl st out pending' next.
   source_actualCachedInstallStep fuel mode exclusive key pins i fe pending decl st=
    INR((out,pending'),next) ==> source_splitPendingExtends pending pending'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_INSTALL_STEP] THEN
  STRUCT_CASES_TAC(ISPEC `source_cachedTrySeparable exclusive key i fe pending decl st`(cases "option")) THEN
  REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  ASM_MESON_TAC[SOURCE_CACHED_SEPARABLE_PENDING;SOURCE_SPLIT_PENDING_REFL]);;
let SOURCE_ACTUAL_CACHED_INSTALL_DECL = new_definition
 `source_actualCachedInstallDecl fuel mode exclusive key pins p decl=
   let i=FST p in let fe=FST(SND p) in let pending=SND(SND p) in
   if source_andPinOk decl then
    match source_actualCachedInstallStep fuel mode exclusive key pins i fe pending decl source_cachedEmpty with
     INL err -> INL(err,i)
     | INR q -> INR(SUC i,FST q)
   else INL(MK_source_error SourceInvalid SourceReservedName,i)`;;
let SOURCE_ACTUAL_CACHED_INSTALL_DECL_RUN = prove
 (`!fuel mode exclusive key pins i fe pending decl j out pending'.
   source_actualCachedInstallDecl fuel mode exclusive key pins(i,fe,pending)decl=INR(j,out,pending') <=>
   source_andPinOk decl /\ j=SUC i /\ ?next.
    source_actualCachedInstallStep fuel mode exclusive key pins i fe pending decl source_cachedEmpty=
     INR((out,pending'),next)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_INSTALL_DECL;LET_DEF;LET_END_DEF;FST;SND] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "sum"] THEN
  STRUCT_CASES_TAC(ISPEC
   `source_actualCachedInstallStep fuel mode exclusive key pins i fe pending decl source_cachedEmpty`
    (cases "sum")) THEN
  REWRITE_TAC[distinctness "sum";injectivity "sum";PAIR_EQ] THEN MESON_TAC[PAIR]);;
let SOURCE_ACTUAL_CACHED_INSTALL_DECL_SIMULATION = prove
 (`!fuel mode exclusive key pins i before pending decl j out pending'.
   source_fueledPrefixShape before /\
   source_actualCachedInstallDecl fuel mode exclusive key pins
    (i,source_indexedMake before,pending)decl=INR(j,out,pending') ==>
   out=source_indexedMake(source_indexedEnv out) /\
   ?originalFuel.source_splitInstallDecl(source_pureKnot mode originalFuel)pins(i,before,pending)decl=
    INR(j,source_indexedEnv out,pending')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_INSTALL_DECL_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `out=source_indexedMake(source_indexedEnv out) /\ source_cachedResidue next /\
   ?f.source_splitInstallStep(source_pureKnot mode f)pins i before pending decl=
    INR(source_indexedEnv out,pending')`
    (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_TAC `f:num`))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_INSTALL_STEP_SIMULATION;SOURCE_CACHED_EMPTY_RESIDUE];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `f:num` THEN
  ASM_REWRITE_TAC[SOURCE_SPLIT_INSTALL_DECL;LET_DEF;LET_END_DEF;FST;SND]);;
let source_actual_cached_install_step_theorems=[
 "SOURCE_CACHED_ORDINARY_SPLIT_SELECT",SOURCE_CACHED_ORDINARY_SPLIT_SELECT;
 "SOURCE_ACTUAL_CACHED_INSTALL_STEP_SIMULATION",SOURCE_ACTUAL_CACHED_INSTALL_STEP_SIMULATION;
 "SOURCE_CACHED_SEPARABLE_PENDING",SOURCE_CACHED_SEPARABLE_PENDING;
 "SOURCE_ACTUAL_CACHED_INSTALL_STEP_PENDING",SOURCE_ACTUAL_CACHED_INSTALL_STEP_PENDING;
 "SOURCE_ACTUAL_CACHED_INSTALL_DECL_RUN",SOURCE_ACTUAL_CACHED_INSTALL_DECL_RUN;
 "SOURCE_ACTUAL_CACHED_INSTALL_DECL_SIMULATION",SOURCE_ACTUAL_CACHED_INSTALL_DECL_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED INSTALL STEP VERIFIED] %s\n%!" name)source_actual_cached_install_step_theorems;;
