(* ParsedC's complete ordinary dispatcher and per-declaration entry flush.
   Separable values retain the source's internal-error branches here;
   Installed.installStepC routes them through their guard/install arms. *)
open Con_leche;;
open Source_actual_cached_axiom;;
open Source_actual_cached_native_definition;;
open Source_actual_cached_reduce_pin;;
open Source_actual_cached_basis_quotient;;
open Source_actual_cached_inductive_dispatch;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_cached_invariant;;
open Source_fueled_scopes;;
open Source_indexed_env;;
open Source_full_dispatch;;
open Source_inference;;
let SOURCE_ACTUAL_CACHED_CHECK_DECL = new_recursive_definition declaration_RECURSION
 `(!fuel mode exclusive key pins fe cv.
    source_actualCachedCheckDecl fuel mode exclusive key pins fe(DeclAxiom cv)=
     source_actualCachedCheckAxiom fuel mode exclusive key fe cv) /\
  (!fuel mode exclusive key pins fe cv value hint.
    source_actualCachedCheckDecl fuel mode exclusive key pins fe(DeclDefn cv value hint)=
     source_actualCachedCheckNativeDefn fuel mode exclusive key pins fe cv value hint) /\
  (!fuel mode exclusive key pins fe cv value.
    source_actualCachedCheckDecl fuel mode exclusive key pins fe(DeclThm cv value)=
     source_cachedThrow(MK_source_error SourceInternal SourceCoreReductionUnsupported)) /\
  (!fuel mode exclusive key pins fe cv value.
    source_actualCachedCheckDecl fuel mode exclusive key pins fe(DeclOpaque cv value)=
     source_actualCachedCheckNativeOpaque fuel mode exclusive key fe cv value) /\
  (!fuel mode exclusive key pins fe kind.
    source_actualCachedCheckDecl fuel mode exclusive key pins fe(DeclBasis kind)=
     source_actualCachedCheckBasis fe kind) /\
  (!fuel mode exclusive key pins fe block np.
    source_actualCachedCheckDecl fuel mode exclusive key pins fe(DeclInd block np)=
     source_actualCachedCheckInductive fuel mode exclusive key fe block np) /\
  (!fuel mode exclusive key pins fe kind cv.
    source_actualCachedCheckDecl fuel mode exclusive key pins fe(DeclQuot kind cv)=
     source_actualCachedCheckQuotient fe kind cv)`;;
let SOURCE_ACTUAL_CACHED_DECL_SIMULATION = prove
 (`!decl fuel mode exclusive key pins before st out next.
   source_fueledPrefixShape before /\ source_cachedOK mode(source_flattenEnv before)st /\
   source_actualCachedCheckDecl fuel mode exclusive key pins(source_indexedMake before)decl st=INR(out,next) ==>
   source_cachedResidue next /\ out=source_indexedMake(source_indexedEnv out) /\
   ?originalFuel.source_checkFullDecl(source_pureKnot mode originalFuel)pins before decl=
    INR(source_indexedEnv out)`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_DECL;SOURCE_CACHED_THROW_NO_RUN] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_AXIOM_SIMULATION;SOURCE_ACTUAL_CACHED_NATIVE_DEFN_SIMULATION;
    SOURCE_ACTUAL_CACHED_NATIVE_OPAQUE_SIMULATION;SOURCE_ACTUAL_CACHED_BASIS_SIMULATION;
    SOURCE_ACTUAL_CACHED_INDUCTIVE_SIMULATION;SOURCE_ACTUAL_CACHED_QUOTIENT_SIMULATION;
    SOURCE_CACHED_OK_RESIDUE;SOURCE_INDEXED_MAKE_ENV]);;
let SOURCE_ACTUAL_CACHED_CHECK_DECL_STEP = new_definition
 `source_actualCachedCheckDeclStep fuel mode exclusive key pins fe decl=
   source_cachedBind source_cachedFlush
    (\unused.source_actualCachedCheckDecl fuel mode exclusive key pins fe decl)`;;
let SOURCE_ACTUAL_CACHED_DECL_STEP_SIMULATION = prove
 (`!fuel mode exclusive key pins before decl st out next.
   source_fueledPrefixShape before /\ source_cachedResidue st /\
   source_actualCachedCheckDeclStep fuel mode exclusive key pins(source_indexedMake before)decl st=
    INR(out,next) ==>
   source_cachedResidue next /\ out=source_indexedMake(source_indexedEnv out) /\
   source_fueledPrefixShape(source_indexedEnv out) /\
   ?originalFuel.source_checkFullDecl(source_pureKnot mode originalFuel)pins before decl=
    INR(source_indexedEnv out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_DECL_STEP;
    SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_FLUSH_RUN] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_DECL_SIMULATION;SOURCE_CACHED_FLUSH_OK;SOURCE_FUELED_PREFIX_STEP]);;
let source_actual_cached_decl_dispatch_theorems=[
 "SOURCE_ACTUAL_CACHED_DECL_SIMULATION",SOURCE_ACTUAL_CACHED_DECL_SIMULATION;
 "SOURCE_ACTUAL_CACHED_DECL_STEP_SIMULATION",SOURCE_ACTUAL_CACHED_DECL_STEP_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED DECL DISPATCH VERIFIED] %s\n%!" name)source_actual_cached_decl_dispatch_theorems;;
