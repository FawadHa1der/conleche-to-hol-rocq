(* Literal separable arms of Cached.Installed.installStepC. NONE means
   dispatch to the ordinary cached declaration checker, never rejection.
   Special Nat/reduce arms and all other declarations remain outside this
   helper until their concrete cached core refinement is available. *)
open Con_leche;;
open Source_cached_install_guards;;
open Source_cached_control;;
open Source_cached_invariant;;
open Source_indexed_env;;
open Source_indexed_lookup_v2;;
open Source_indexed_full_chain;;
open Source_indexed_push_chain;;
open Source_split_install;;
open Source_split_checks;;
open Source_table_records;;
open Source_inference;;
open Source_lambda;;
let SOURCE_CACHED_PENDING_RECORD = new_definition
 `source_cachedPendingRecord kind cv value i fe pending =
   APPEND pending[SourceSplitPending(SourceSplitGroup kind cv value)i(source_indexedVisible fe)]`;;
let SOURCE_CACHED_TRY_SEPARABLE = new_recursive_definition declaration_RECURSION
 `(!exclusive key i fe pending cv st.
    source_cachedTrySeparable exclusive key i fe pending(DeclAxiom cv)st=NONE) /\
  (!exclusive key i fe pending cv value hint st.
    source_cachedTrySeparable exclusive key i fe pending(DeclDefn cv value hint)st=
     if MEM(cv_name cv)source_natOpNames \/ MEM(cv_name cv)source_natWfNames then NONE
     else SOME(source_bind(source_cachedInstallGuards exclusive key fe cv value st)(\checked.
      INR((source_indexedPush fe(CIDefn cv value hint),
       source_cachedPendingRecord SourceSplitDefn cv value i fe pending),SND checked)))) /\
  (!exclusive key i fe pending cv value st.
    source_cachedTrySeparable exclusive key i fe pending(DeclThm cv value)st=
     SOME(source_bind(source_cachedFlush st)(\flushed.
      source_bind(source_cachedInstallHeader exclusive key fe cv(SND flushed))(\checked.
       INR((source_indexedPush fe(CIThm cv),
        source_cachedPendingRecord SourceSplitThm cv value i fe pending),SND checked))))) /\
  (!exclusive key i fe pending cv value st.
    source_cachedTrySeparable exclusive key i fe pending(DeclOpaque cv value)st=
     if MEM(cv_name cv)source_reduceOpNames then NONE
     else SOME(source_bind(source_cachedInstallGuards exclusive key fe cv value st)(\checked.
      INR((source_indexedPush fe(CIAxiom cv),
       source_cachedPendingRecord SourceSplitOpaque cv value i fe pending),SND checked)))) /\
  (!exclusive key i fe pending kind st.
    source_cachedTrySeparable exclusive key i fe pending(DeclBasis kind)st=NONE) /\
  (!exclusive key i fe pending block np st.
    source_cachedTrySeparable exclusive key i fe pending(DeclInd block np)st=NONE) /\
  (!exclusive key i fe pending kind cv st.
    source_cachedTrySeparable exclusive key i fe pending(DeclQuot kind cv)st=NONE)`;;
let SOURCE_CACHED_SEPARABLE_REFINEMENT = prove
 (`!decl mode exclusive key i before pending st out pending' next.
   source_cachedResidue st /\
   source_cachedTrySeparable exclusive key i(source_indexedMake before)pending decl st=
    SOME(INR((out,pending'),next)) ==>
   ?after. out=source_indexedMake after /\ next=source_cachedFlushed st /\
    source_cachedOK mode(source_flattenEnv before)next /\ source_cachedResidue next /\
    !r pins. source_splitInstallStep r pins i before pending decl=INR(after,pending')`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CACHED_TRY_SEPARABLE;distinctness "option"] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  SIMP_TAC[SOURCE_CACHED_GUARDS_REFINEMENT;SOURCE_CACHED_HEADER_REFINEMENT;
    SOURCE_INDEXED_MAKE_FIND;SOURCE_FLATTEN_FIND;SOURCE_CACHED_FLUSH_RUN;
    SOURCE_BIND_INR;SND;injectivity "option";SOURCE_CACHED_LIFT;SOURCE_BIND_SUCCESS;
    injectivity "sum";PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_PUSH_MAKE;SOURCE_CACHED_PENDING_RECORD;SOURCE_INDEXED_MAKE_ENV] THEN
  ASM_MESON_TAC[SOURCE_CACHED_FLUSH_OK;SOURCE_CACHED_FLUSH_RESIDUE;
    SOURCE_SPLIT_INSTALL_STEP;SOURCE_SPLIT_RECORD;SOURCE_BIND_SUCCESS;injectivity "sum"]);;
let SOURCE_CACHED_SEPARABLE_FUEL_WITNESS = prove
 (`!decl mode exclusive key i before pending st out pending' next pins.
   source_cachedResidue st /\
   source_cachedTrySeparable exclusive key i(source_indexedMake before)pending decl st=
    SOME(INR((out,pending'),next)) ==>
   out=source_indexedMake(source_indexedEnv out) /\
   source_cachedResidue next /\
   ?fuel. source_splitInstallStep(source_pureKnot mode fuel)pins i before pending decl=
    INR(source_indexedEnv out,pending')`,
  MESON_TAC[SOURCE_CACHED_SEPARABLE_REFINEMENT;SOURCE_INDEXED_MAKE_ENV]);;
let SOURCE_CACHED_SEPARABLE_CHAIN = prove
 (`!decl exclusive key i before pending st out pending' next.
   source_cachedResidue st /\
   source_cachedTrySeparable exclusive key i(source_indexedMake before)pending decl st=
    SOME(INR((out,pending'),next)) ==> source_indexedPushChain before out`,
  MESON_TAC[SOURCE_CACHED_SEPARABLE_REFINEMENT;SOURCE_INDEXED_SPLIT_STEP_CHAIN]);;
let SOURCE_CACHED_THEOREM_RAW_INSTALL = prove
 (`!exclusive key i fe pending cv value st.
   source_cachedInstallHeader exclusive key fe cv(source_cachedFlushed st)=INR(T,source_cachedFlushed st) ==>
   source_cachedTrySeparable exclusive key i fe pending(DeclThm cv value)st=
    SOME(INR((source_indexedPush fe(CIThm cv),
     APPEND pending[SourceSplitPending(SourceSplitGroup SourceSplitThm cv value)i(source_indexedVisible fe)]),
     source_cachedFlushed st))`,
  SIMP_TAC[SOURCE_CACHED_TRY_SEPARABLE;SOURCE_CACHED_FLUSH_RUN;SOURCE_BIND_INR;SND;SOURCE_CACHED_PENDING_RECORD]);;
let source_cached_separable_install_theorems=[
 "SOURCE_CACHED_SEPARABLE_REFINEMENT",SOURCE_CACHED_SEPARABLE_REFINEMENT;
 "SOURCE_CACHED_SEPARABLE_FUEL_WITNESS",SOURCE_CACHED_SEPARABLE_FUEL_WITNESS;
 "SOURCE_CACHED_SEPARABLE_CHAIN",SOURCE_CACHED_SEPARABLE_CHAIN;
 "SOURCE_CACHED_THEOREM_RAW_INSTALL",SOURCE_CACHED_THEOREM_RAW_INSTALL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED SEPARABLE INSTALL VERIFIED] %s\n%!" name)source_cached_separable_install_theorems;;
