(* Cached.Installed's actual syntactic installation stages. The two DAG
   walkers are local to a guard call; only flush changes CState. Inference
   is absent from these stages, and theorem values are not examined here. *)
open Con_leche;;
open Source_cached_control;;
open Source_cached_invariant;;
open Source_cached_resolution_walk;;
open Source_cached_parameter_walk;;
open Source_indexed_literal_guards;;
open Source_split_checks;;
open Source_indexed_env;;
open Source_inference;;
open Source_lambda;;
open Source_declaration_checks;;
open Source_defeq_body;;
open Source_constants;;
let SOURCE_CACHED_LIFT = new_definition
 `source_cachedLift (result:source_error+A) (st:source_cached_state)=source_bind result(\value. INR(value,st))`;;
let SOURCE_CACHED_INSTALL_HEADER = new_definition
 `source_cachedInstallHeader exclusive key fe cv st = source_cachedLift
   (source_bind(source_guard(source_indexedFind fe(cv_name cv)=NONE)SourceInvalid SourceDuplicateName)(\unused.
    source_bind(source_guard(~MEM(cv_name cv)source_reservedBasisNames)SourceInvalid SourceReservedName)(\unused.
    source_bind(source_guard(source_nameNodup(cv_lparams cv))SourceInvalid SourceDuplicateLevels)(\unused.
    source_bind(source_guard(source_bvarBound(cv_type cv)=0)SourceInvalid SourceLooseVariable)(\unused.
    source_bind(source_guard(~source_hasFvar(cv_type cv))SourceInvalid SourceFreeVariable)(\unused.
    source_bind(source_guard(source_cachedParamsDefined exclusive key(cv_lparams cv)(cv_type cv))
      SourceInvalid SourceUndeclaredLevel)(\unused.
    source_guard(source_cachedConstsResolve exclusive key fe(cv_type cv))
      (source_indexedUnresolvedKind fe(cv_type cv))SourceUnresolvedConstant)))))))st`;;
let SOURCE_CACHED_INSTALL_VALUE = new_definition
 `source_cachedInstallValue exclusive key fe cv value st = source_cachedLift
   (source_bind(source_guard(source_bvarBound value=0)SourceInvalid SourceLooseVariable)(\unused.
    source_bind(source_guard(~source_hasFvar value)SourceInvalid SourceFreeVariable)(\unused.
    source_bind(source_guard(source_cachedParamsDefined exclusive key(cv_lparams cv)value)
      SourceInvalid SourceUndeclaredLevel)(\unused.
    source_guard(source_cachedConstsResolve exclusive key fe value)
      (source_indexedUnresolvedKind fe value)SourceUnresolvedConstant))))st`;;
let SOURCE_CACHED_INSTALL_GUARDS = new_definition
 `source_cachedInstallGuards exclusive key fe cv value st =
   source_bind(source_cachedFlush st)(\first.
    source_bind(source_cachedInstallHeader exclusive key fe cv(SND first))(\second.
      source_cachedInstallValue exclusive key fe cv value(SND second)))`;;
let SOURCE_CACHED_LIFT_RUN = prove
 (`!result:source_error+A. !st value next.
   source_cachedLift result st=INR(value,next) <=> result=INR value /\ next=st`,
  REWRITE_TAC[SOURCE_CACHED_LIFT;SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN MESON_TAC[]);;
let SOURCE_CACHED_LIFT_BIND = prove
 (`!result:source_error+A. !cont:A->source_error+B. !st.
   source_bind(source_cachedLift result st)(\p. source_cachedLift(cont(FST p))(SND p))=
   source_cachedLift(source_bind result cont)st`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `result:source_error+A`(cases "sum")) THEN
  REWRITE_TAC[SOURCE_CACHED_LIFT;SOURCE_BIND_INL;SOURCE_BIND_INR;FST;SND]);;
let SOURCE_CACHED_HEADER_REFINEMENT = prove
 (`!exclusive key fe env cv st. (!name. source_indexedFind fe name=Env_find env name) ==>
   source_cachedInstallHeader exclusive key fe cv st=source_cachedLift(source_splitInstallHeader env cv)st`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_CACHED_INSTALL_HEADER;SOURCE_SPLIT_INSTALL_HEADER;
    SOURCE_CACHED_PARAMS_DEFINED_SPEC;SOURCE_CACHED_CONSTS_RESOLVE_REFINEMENT;SOURCE_INDEXED_UNRESOLVED_KIND_EQ]);;
let SOURCE_CACHED_VALUE_REFINEMENT = prove
 (`!exclusive key fe env cv value st. (!name. source_indexedFind fe name=Env_find env name) ==>
   source_cachedInstallValue exclusive key fe cv value st=source_cachedLift(source_splitInstallValue env cv value)st`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_CACHED_INSTALL_VALUE;SOURCE_SPLIT_INSTALL_VALUE;
    SOURCE_CACHED_PARAMS_DEFINED_SPEC;SOURCE_CACHED_CONSTS_RESOLVE_REFINEMENT;SOURCE_INDEXED_UNRESOLVED_KIND_EQ]);;
let SOURCE_CACHED_GUARDS_REFINEMENT = prove
 (`!exclusive key fe env cv value st. (!name. source_indexedFind fe name=Env_find env name) ==>
   source_cachedInstallGuards exclusive key fe cv value st=
    source_cachedLift(source_splitInstallGuards env cv value)(source_cachedFlushed st)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_CACHED_INSTALL_GUARDS;SOURCE_CACHED_FLUSH_RUN;SOURCE_BIND_INR;SND;
    SOURCE_CACHED_HEADER_REFINEMENT;SOURCE_CACHED_VALUE_REFINEMENT] THEN
  REWRITE_TAC[SOURCE_SPLIT_INSTALL_GUARDS;SOURCE_CACHED_LIFT;SOURCE_BIND_SUCCESS] THEN
  STRUCT_CASES_TAC(ISPEC `source_splitInstallHeader env cv`(cases "sum")) THEN
  REWRITE_TAC[SOURCE_BIND_INL;SOURCE_BIND_INR;SND]);;
let SOURCE_CACHED_HEADER_RUN = prove
 (`!mode exclusive key fe env cv st unit next.
   source_cachedOK mode env st /\ (!name. source_indexedFind fe name=Env_find env name) /\
   source_cachedInstallHeader exclusive key fe cv st=INR(unit,next) ==>
   unit=T /\ next=st /\ source_cachedOK mode env next /\
   source_wscoped 0(cv_type cv) /\ source_splitInstallHeader env cv=INR T`,
  MESON_TAC[SOURCE_CACHED_HEADER_REFINEMENT;SOURCE_CACHED_LIFT_RUN;SOURCE_SPLIT_HEADER_RUN;
    SOURCE_HAS_FVAR;SOURCE_ZERO_RANGE_SCOPED]);;
let SOURCE_CACHED_VALUE_RUN = prove
 (`!mode exclusive key fe env cv value st unit next.
   source_cachedOK mode env st /\ (!name. source_indexedFind fe name=Env_find env name) /\
   source_cachedInstallValue exclusive key fe cv value st=INR(unit,next) ==>
   unit=T /\ next=st /\ source_cachedOK mode env next /\
   source_wscoped 0 value /\ source_splitInstallValue env cv value=INR T`,
  MESON_TAC[SOURCE_CACHED_VALUE_REFINEMENT;SOURCE_CACHED_LIFT_RUN;SOURCE_SPLIT_VALUE_RUN;
    SOURCE_HAS_FVAR;SOURCE_ZERO_RANGE_SCOPED]);;
let SOURCE_CACHED_GUARDS_RUN = prove
 (`!mode exclusive key fe env cv value st unit next.
   source_cachedResidue st /\ (!name. source_indexedFind fe name=Env_find env name) /\
   source_cachedInstallGuards exclusive key fe cv value st=INR(unit,next) ==>
   unit=T /\ next=source_cachedFlushed st /\ source_cachedOK mode env next /\
   source_cachedResidue next /\ source_wscoped 0(cv_type cv) /\ source_wscoped 0 value /\
   source_splitInstallHeader env cv=INR T /\ source_splitInstallValue env cv value=INR T`,
  MESON_TAC[SOURCE_CACHED_GUARDS_REFINEMENT;SOURCE_CACHED_LIFT_RUN;SOURCE_SPLIT_INSTALL_GUARDS;
    SOURCE_BIND_SUCCESS;SOURCE_SPLIT_HEADER_RUN;SOURCE_SPLIT_VALUE_RUN;SOURCE_HAS_FVAR;
    SOURCE_ZERO_RANGE_SCOPED;SOURCE_CACHED_FLUSH_OK;SOURCE_CACHED_FLUSH_RESIDUE]);;
let source_cached_install_guards_theorems=[
 "SOURCE_CACHED_LIFT_RUN",SOURCE_CACHED_LIFT_RUN;
 "SOURCE_CACHED_LIFT_BIND",SOURCE_CACHED_LIFT_BIND;
 "SOURCE_CACHED_HEADER_REFINEMENT",SOURCE_CACHED_HEADER_REFINEMENT;
 "SOURCE_CACHED_VALUE_REFINEMENT",SOURCE_CACHED_VALUE_REFINEMENT;
 "SOURCE_CACHED_GUARDS_REFINEMENT",SOURCE_CACHED_GUARDS_REFINEMENT;
 "SOURCE_CACHED_HEADER_RUN",SOURCE_CACHED_HEADER_RUN;
 "SOURCE_CACHED_VALUE_RUN",SOURCE_CACHED_VALUE_RUN;
 "SOURCE_CACHED_GUARDS_RUN",SOURCE_CACHED_GUARDS_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED INSTALL GUARDS VERIFIED] %s\n%!" name)source_cached_install_guards_theorems;;
