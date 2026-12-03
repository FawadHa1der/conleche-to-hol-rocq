(* ParsedC's inductive dispatch: pinned blocks precede parameter and
   shape tests. The unrecognised branch checks every former before its
   unconditional decline; recognised nested and erased blocks use the
   same complete cached block driver. *)
open Con_leche;;
open Source_actual_cached_decl_common;;
open Source_actual_cached_basis_quotient;;
open Source_actual_cached_block_tail;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_cached_inference_operations;;
open Source_cached_invariant;;
open Source_fuel_run_composition;;
open Source_fueled_scopes;;
open Source_indexed_env;;
open Source_full_dispatch;;
open Source_inductive_stage;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ACTUAL_CACHED_SHAPELESS_FORMERS = new_recursive_definition list_RECURSION
 `(!fuel mode exclusive key fe.
    source_actualCachedShapelessFormers [] fuel mode exclusive key fe=source_cachedPure T) /\
  (!ci rest fuel mode exclusive key fe.
    source_actualCachedShapelessFormers(CONS ci rest)fuel mode exclusive key fe=
     source_cachedBind(match ci with
       CIIndAll cv caps -> source_actualCachedCheckConstant fuel mode exclusive key fe cv
       | _ -> source_cachedPure T)
      (\unused.source_actualCachedShapelessFormers rest fuel mode exclusive key fe))`;;
let SOURCE_ACTUAL_CACHED_SHAPELESS = new_definition
 `source_actualCachedShapeless fuel mode exclusive key fe block=
   source_cachedBind(source_actualCachedShapelessFormers block fuel mode exclusive key fe)
    (\unused.source_cachedThrow(MK_source_error SourceUnsupported SourceFormerTelescope))`;;
let SOURCE_ACTUAL_CACHED_CHECK_INDUCTIVE = new_definition
 `source_actualCachedCheckInductive fuel mode exclusive key fe block np=
   match source_basisPinHit block with
    SOME kind -> source_actualCachedCheckBasis fe kind
    | NONE -> source_cachedBind(source_cachedRequire(source_indParamsOk np block)
      SourceInvalid SourceParameterMismatch)(\unused.
      match source_blockShape np block with
       SOME p -> source_actualCachedCheckBlock fuel mode exclusive key fe block p
       | NONE -> source_actualCachedShapeless fuel mode exclusive key fe block)`;;
let SOURCE_ACTUAL_CACHED_SHAPELESS_NEVER = prove
 (`!fuel mode exclusive key fe block st out next.
   ~(source_actualCachedShapeless fuel mode exclusive key fe block st=INR(out,next))`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_SHAPELESS;SOURCE_CACHED_BIND_RUN;
    SOURCE_CACHED_THROW_NO_RUN]);;
let SOURCE_ACTUAL_CACHED_INDUCTIVE_RUN = prove
 (`!fuel mode exclusive key fe block np st out next.
   source_actualCachedCheckInductive fuel mode exclusive key fe block np st=INR(out,next) <=>
   (?kind.source_basisPinHit block=SOME kind /\
     source_actualCachedCheckBasis fe kind st=INR(out,next)) \/
   (source_basisPinHit block=NONE /\ source_indParamsOk np block /\
    ?p.source_blockShape np block=SOME p /\
     source_actualCachedCheckBlock fuel mode exclusive key fe block p st=INR(out,next))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_INDUCTIVE] THEN
  STRUCT_CASES_TAC(ISPEC `source_basisPinHit block`(cases "option")) THEN
  ASM_REWRITE_TAC[distinctness "option";injectivity "option";
    SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_REQUIRE_RUN] THENL
   [STRUCT_CASES_TAC(ISPEC `source_blockShape np block`(cases "option")) THEN
    ASM_REWRITE_TAC[distinctness "option";injectivity "option";
      SOURCE_ACTUAL_CACHED_SHAPELESS_NEVER] THEN MESON_TAC[];
    MESON_TAC[]]);;
let SOURCE_ACTUAL_CACHED_INDUCTIVE_SIMULATION = prove
 (`!fuel mode exclusive key before block np st out next pins.
   source_fueledPrefixShape before /\ source_cachedOK mode(source_flattenEnv before)st /\
   source_actualCachedCheckInductive fuel mode exclusive key(source_indexedMake before)block np st=
    INR(out,next) ==>
   source_cachedResidue next /\ out=source_indexedMake(source_indexedEnv out) /\
   ?originalFuel.source_checkFullDecl(source_pureKnot mode originalFuel)pins before(DeclInd block np)=
    INR(source_indexedEnv out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDUCTIVE_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC)) THENL
   [SUBGOAL_THEN `?kind.source_basisPinHit block=SOME kind /\
     source_actualCachedCheckBasis(source_indexedMake before)kind st=INR(out,next)`
      (X_CHOOSE_THEN `kind:basis_kind` STRIP_ASSUME_TAC) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `next=st /\ ?after.out=source_indexedMake after /\
     !r ps.source_checkFullDecl r ps before(DeclBasis kind)=INR after`
      (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `after:source_full_env` STRIP_ASSUME_TAC)) THENL
     [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BASIS_SIMULATION];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_INDEXED_MAKE_ENV] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_CACHED_OK_RESIDUE];ALL_TAC] THEN
    EXISTS_TAC `0` THEN
    ASM_MESON_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_FULL_INDUCTIVE_BASIS_FIRST];
    SUBGOAL_THEN `source_basisPinHit block=NONE /\ source_indParamsOk np block /\
     ?p.source_blockShape np block=SOME p /\
      source_actualCachedCheckBlock fuel mode exclusive key(source_indexedMake before)block p st=INR(out,next)`
      (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `p:source_block_shape` STRIP_ASSUME_TAC))) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `(!env.source_cachedOK mode env next) /\ source_cachedResidue next /\
     out=source_indexedMake(source_indexedEnv out) /\
     source_fuelRuns(\f.source_checkBlock(source_pureKnot mode f)before block p)(source_indexedEnv out)`
      STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CHECK_BLOCK_SIMULATION;SOURCE_CACHED_OK_RESIDUE];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_FULL_DECL;SOURCE_FULL_INDUCTIVE_RUN]]);;
let source_actual_cached_inductive_dispatch_theorems=[
 "SOURCE_ACTUAL_CACHED_SHAPELESS_NEVER",SOURCE_ACTUAL_CACHED_SHAPELESS_NEVER;
 "SOURCE_ACTUAL_CACHED_INDUCTIVE_RUN",SOURCE_ACTUAL_CACHED_INDUCTIVE_RUN;
 "SOURCE_ACTUAL_CACHED_INDUCTIVE_SIMULATION",SOURCE_ACTUAL_CACHED_INDUCTIVE_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED INDUCTIVE DISPATCH VERIFIED] %s\n%!" name)source_actual_cached_inductive_dispatch_theorems;;
