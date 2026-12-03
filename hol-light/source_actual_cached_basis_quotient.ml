(* Cached basis and quotient arms: prerequisite before sequential index
   pushes, exact pin tests, and no memo mutation. The quotient type slot
   installs the whole block; the other slots return the input index. *)
open Con_leche;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_cached_inference_operations;;
open Source_indexed_env;;
open Source_indexed_lookup_v2;;
open Source_table_records;;
open Source_full_dispatch;;
open Source_basis_stage;;
open Source_basis_syntax;;
open Source_quotient_stage;;
open Source_pins;;
open Source_inference;;
open Source_lambda;;
open Source_declaration_checks;;
let SOURCE_ACTUAL_CACHED_BASIS_ONE = new_definition
 `source_actualCachedBasisOne fe ci=
   source_cachedBind(source_cachedRequire(source_indexedFind fe(ci_name ci)=NONE)
    SourceInvalid SourceDuplicateName)(\unused.source_cachedPure(source_indexedPush fe ci))`;;
let SOURCE_ACTUAL_CACHED_BASIS_MANY = new_recursive_definition list_RECURSION
 `(!fe.source_actualCachedBasisMany [] fe=source_cachedPure fe) /\
  (!ci rest fe.source_actualCachedBasisMany(CONS ci rest)fe=
   source_cachedBind(source_actualCachedBasisOne fe ci)(\next.source_actualCachedBasisMany rest next))`;;
let SOURCE_ACTUAL_CACHED_CHECK_BASIS = new_definition
 `source_actualCachedCheckBasis fe kind=
   source_cachedBind(if kind=BasisQuot then
    source_cachedRequire(source_indexedFind fe eqName=SOME eqCI)SourceUnsupported SourceMissingContainer
    else source_cachedPure T)(\unused.source_actualCachedBasisMany(source_basisDeclarations kind)fe)`;;
let SOURCE_ACTUAL_CACHED_CHECK_QUOTIENT = new_definition
 `source_actualCachedCheckQuotient fe kind cv=
   if source_quotPinHit kind cv then
    if kind=QType then source_actualCachedCheckBasis fe BasisQuot else source_cachedPure fe
   else source_cachedThrow(MK_source_error SourceUnsupported SourceFormerTelescope)`;;
let SOURCE_ACTUAL_CACHED_BASIS_ONE_RUN = prove
 (`!fe ci st out next.source_actualCachedBasisOne fe ci st=INR(out,next) <=>
   source_indexedFind fe(ci_name ci)=NONE /\ out=source_indexedPush fe ci /\ next=st`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_BASIS_ONE;SOURCE_CACHED_BIND_RUN;
    SOURCE_CACHED_REQUIRE_RUN;SOURCE_CACHED_PURE_RUN] THEN MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_BASIS_MANY_REFINEMENT = prove
 (`!ds before st out next.
   source_actualCachedBasisMany ds(source_indexedMake before)st=INR(out,next) ==>
   next=st /\ ?env.out=source_indexedMake(source_fullSetConsts(env_consts env)before) /\
    source_installBasisMany ds(source_flattenEnv before)=INR env`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_BASIS_MANY;SOURCE_CACHED_PURE_RUN] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `source_flattenEnv before` THEN
    ASM_REWRITE_TAC[SOURCE_INSTALL_BASIS_MANY;SOURCE_FULL_SET_CONSTS;
      SOURCE_FLATTEN_ENV;env_consts;SOURCE_FULL_ENV_REBUILD];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_BASIS_MANY;SOURCE_CACHED_BIND_RUN;
    SOURCE_ACTUAL_CACHED_BASIS_ONE_RUN;SOURCE_INDEXED_MAKE_FIND;SOURCE_INDEXED_PUSH_MAKE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `source_fullFind before(ci_name h)=NONE /\
   source_actualCachedBasisMany t(source_indexedMake(source_fullAddConst h before))st=INR(out,next)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_fullAddConst h before`;`st:source_cached_state`;
    `out:source_indexed_env`;`next:source_cached_state`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `env:kenv` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `env:kenv` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_FULL_SET_CONSTS;SOURCE_FULL_ADD_CONST;SOURCE_FULL_TABLES];
    ASM_REWRITE_TAC[SOURCE_INSTALL_BASIS_MANY;SOURCE_INSTALL_BASIS_ONE;
      SOURCE_FLATTEN_FIND;SOURCE_GUARD;SOURCE_BIND_INR] THEN
    ASM_MESON_TAC[SOURCE_FLATTEN_ADD_CONST;n_add]]);;
let SOURCE_ACTUAL_CACHED_BASIS_PREREQUISITE = prove
 (`!kind before st unit next.
   (if kind=BasisQuot then
     source_cachedRequire(source_indexedFind(source_indexedMake before)eqName=SOME eqCI)
      SourceUnsupported SourceMissingContainer else source_cachedPure T)st=INR(unit,next) <=>
   unit=T /\ next=st /\ source_basisPrerequisite(source_flattenEnv before)kind`,
  MATCH_MP_TAC basis_kind_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[distinctness "basis_kind";SOURCE_BASIS_PREREQUISITE;
    SOURCE_CACHED_REQUIRE_RUN;SOURCE_CACHED_PURE_RUN;SOURCE_INDEXED_MAKE_FIND;
    SOURCE_FLATTEN_FIND] THEN MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_BASIS_SIMULATION = prove
 (`!before kind st out next.
   source_actualCachedCheckBasis(source_indexedMake before)kind st=INR(out,next) ==>
   next=st /\ ?after.out=source_indexedMake after /\
    !r pins.source_checkFullDecl r pins before(DeclBasis kind)=INR after`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_BASIS;SOURCE_CACHED_BIND_RUN;
    SOURCE_ACTUAL_CACHED_BASIS_PREREQUISITE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `next=st /\ ?env.out=source_indexedMake(source_fullSetConsts(env_consts env)before) /\
   source_installBasisMany(source_basisDeclarations kind)(source_flattenEnv before)=INR env`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BASIS_MANY_REFINEMENT];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `source_fullSetConsts(env_consts env)before` THEN
  ASM_REWRITE_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_FULL_LIFT;SOURCE_CHECK_BASIS;
    SOURCE_GUARD;SOURCE_BIND_INR]);;
let SOURCE_ACTUAL_CACHED_QUOTIENT_SIMULATION = prove
 (`!before kind cv st out next.
   source_actualCachedCheckQuotient(source_indexedMake before)kind cv st=INR(out,next) ==>
   next=st /\ ?after.out=source_indexedMake after /\
    !r pins.source_checkFullDecl r pins before(DeclQuot kind cv)=INR after`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_QUOTIENT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_THROW_NO_RUN] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `next=st /\ ?after.out=source_indexedMake after /\
     !r pins.source_checkFullDecl r pins before(DeclBasis BasisQuot)=INR after`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BASIS_SIMULATION];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `after:source_full_env` THEN
    ASM_MESON_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_CHECK_QUOTIENT];
    REWRITE_TAC[SOURCE_CACHED_PURE_RUN] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `before:source_full_env` THEN
    ASM_REWRITE_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_CHECK_QUOTIENT;SOURCE_FULL_LIFT;
      SOURCE_BIND_INR;SOURCE_FULL_SET_CONSTS;SOURCE_FLATTEN_ENV;env_consts;SOURCE_FULL_ENV_REBUILD]]);;
let source_actual_cached_basis_quotient_theorems=[
 "SOURCE_ACTUAL_CACHED_BASIS_ONE_RUN",SOURCE_ACTUAL_CACHED_BASIS_ONE_RUN;
 "SOURCE_ACTUAL_CACHED_BASIS_MANY_REFINEMENT",SOURCE_ACTUAL_CACHED_BASIS_MANY_REFINEMENT;
 "SOURCE_ACTUAL_CACHED_BASIS_PREREQUISITE",SOURCE_ACTUAL_CACHED_BASIS_PREREQUISITE;
 "SOURCE_ACTUAL_CACHED_BASIS_SIMULATION",SOURCE_ACTUAL_CACHED_BASIS_SIMULATION;
 "SOURCE_ACTUAL_CACHED_QUOTIENT_SIMULATION",SOURCE_ACTUAL_CACHED_QUOTIENT_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED BASIS QUOTIENT VERIFIED] %s\n%!" name)source_actual_cached_basis_quotient_theorems;;
