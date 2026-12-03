(* ParInstall.valueStep: the actual syntactic guard runs from an empty
   cache and discards that cache only at the record boundary. Ordinary
   declaration checking is selected only when this literal branch is NONE. *)
open Con_leche;;
open Source_actual_cached_indexed_production;;
open Source_actual_cached_indexed_blocks;;
open Source_cached_separable_install;;
open Source_cached_index_congruence;;
open Source_cached_install_guards;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_indexed_env;;
open Source_split_checks;;
open Source_split_install;;
open Source_inference;;
let SOURCE_ACTUAL_CACHED_VALUE_STEP = new_recursive_definition declaration_RECURSION
 `(!exclusive key fe cv.source_actualCachedValueStep exclusive key fe(DeclAxiom cv)=NONE) /\
  (!exclusive key fe cv value hint.source_actualCachedValueStep exclusive key fe(DeclDefn cv value hint)=
   if MEM(cv_name cv)source_natOpNames \/ MEM(cv_name cv)source_natWfNames then NONE
   else SOME(source_bind(source_cachedInstallGuards exclusive key fe cv value source_cachedEmpty)
    (\checked.INR(CIDefn cv value hint,SourceSplitGroup SourceSplitDefn cv value)))) /\
  (!exclusive key fe cv value.source_actualCachedValueStep exclusive key fe(DeclThm cv value)=
   SOME(source_bind(source_cachedInstallHeader exclusive key fe cv(source_cachedFlushed source_cachedEmpty))
    (\checked.INR(CIThm cv,SourceSplitGroup SourceSplitThm cv value)))) /\
  (!exclusive key fe cv value.source_actualCachedValueStep exclusive key fe(DeclOpaque cv value)=
   if MEM(cv_name cv)source_reduceOpNames then NONE
   else SOME(source_bind(source_cachedInstallGuards exclusive key fe cv value source_cachedEmpty)
    (\checked.INR(CIAxiom cv,SourceSplitGroup SourceSplitOpaque cv value)))) /\
  (!exclusive key fe kind.source_actualCachedValueStep exclusive key fe(DeclBasis kind)=NONE) /\
  (!exclusive key fe block np.source_actualCachedValueStep exclusive key fe(DeclInd block np)=NONE) /\
  (!exclusive key fe kind cv.source_actualCachedValueStep exclusive key fe(DeclQuot kind cv)=NONE)`;;
let SOURCE_INDEXED_PUSH_PENDING = new_recursive_definition option_RECURSION
 `(!pending i v.source_indexedPushPending pending i v NONE=pending) /\
  (!group pending i v.source_indexedPushPending pending i v(SOME group)=
   APPEND pending[SourceSplitPending group i v])`;;
let SOURCE_ACTUAL_CACHED_VALUE_STEP_CONGRUENCE = prove
 (`!decl exclusive key left right.(!n.source_indexedFind left n=source_indexedFind right n) ==>
   source_actualCachedValueStep exclusive key left decl=source_actualCachedValueStep exclusive key right decl`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_VALUE_STEP;SOURCE_CACHED_HEADER_CONGRUENCE;
    SOURCE_CACHED_GUARDS_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_VALUE_BRANCH_NONE = prove
 (`!decl exclusive key worker fe i pending st.
   source_actualCachedValueStep exclusive key worker decl=NONE <=>
    source_cachedTrySeparable exclusive key i fe pending decl st=NONE`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_VALUE_STEP;SOURCE_CACHED_TRY_SEPARABLE] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"]));;
let SOURCE_ACTUAL_CACHED_VALUE_NONE_ORDINARY = prove
 (`!decl fuel mode exclusive key pins i fe pending worker.
   source_actualCachedValueStep exclusive key worker decl=NONE ==>
   source_actualCachedIndexedInstallStep fuel mode exclusive key pins i fe pending decl=
    source_cachedBind(source_actualCachedIndexedCheckDeclStep fuel mode exclusive key pins fe decl)
     (\out.source_cachedPure(out,pending))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM;SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_STEP] THEN
  ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_VALUE_BRANCH_NONE]);;
let SOURCE_CACHED_DROP_VALUE_ALGEBRA = prove
 (`!checked:source_error+(bool#source_cached_state). !ci group fe pending i.
   source_bind(source_bind checked(\answer.INR((source_indexedPush fe ci,
     APPEND pending[SourceSplitPending group i(source_indexedVisible fe)]),SND answer)))
     (\q.INR(FST q))=
   source_bind(source_bind checked(\answer.INR(ci,group)))
    (\q.INR(source_indexedPush fe(FST q),
      APPEND pending[SourceSplitPending(SND q)i(source_indexedVisible fe)]))`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `checked:source_error+(bool#source_cached_state)`(cases "sum")) THEN
  REWRITE_TAC[SOURCE_BIND_INL;SOURCE_BIND_INR;FST;SND]);;
let SOURCE_ACTUAL_CACHED_VALUE_STEP_INSTALL = prove
 (`!decl exclusive key worker fe r fuel mode pins i pending.
   (!n.source_indexedFind worker n=source_indexedFind fe n) /\
   source_actualCachedValueStep exclusive key worker decl=SOME r ==>
   source_bind(source_actualCachedIndexedInstallStep fuel mode exclusive key pins i fe pending decl source_cachedEmpty)
    (\q.INR(FST q))=
   source_bind r(\q.INR(source_indexedPush fe(FST q),
    APPEND pending[SourceSplitPending(SND q)i(source_indexedVisible fe)]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_actualCachedValueStep exclusive key fe decl=SOME r` MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_VALUE_STEP_CONGRUENCE];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `decl:declaration`(cases "declaration")) THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_VALUE_STEP;SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_STEP;
    SOURCE_CACHED_TRY_SEPARABLE;SOURCE_CACHED_PENDING_RECORD;SOURCE_CACHED_FLUSH_RUN;
    SOURCE_BIND_INR;SND] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"]) THEN
  REWRITE_TAC[injectivity "option"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SOURCE_CACHED_DROP_VALUE_ALGEBRA]);;
let SOURCE_ACTUAL_CACHED_VALUE_COMMIT = prove
 (`!decl exclusive key worker fe ci group fuel mode pins i pending.
   (!n.source_indexedFind worker n=source_indexedFind fe n) /\ source_andPinOk decl /\
   source_actualCachedValueStep exclusive key worker decl=SOME(INR(ci,group)) ==>
   source_actualCachedIndexedInstallDecl fuel mode exclusive key pins(i,fe,pending)decl=
    INR(SUC i,source_indexedPush fe ci,source_indexedPushPending pending i(source_indexedVisible fe)(SOME group))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`decl:declaration`;`exclusive:kexpr->bool`;`key:kexpr->num->num`;
    `worker:source_indexed_env`;`fe:source_indexed_env`;
    `INR(ci,group):source_error+(constant_info#source_split_group)`;`fuel:num`;`mode:source_mode`;
    `pins:nat_pin_set list`;`i:num`;`pending:source_split_pending list`]
    SOURCE_ACTUAL_CACHED_VALUE_STEP_INSTALL) THEN ASM_REWRITE_TAC[SOURCE_BIND_INR;FST;SND] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_DECL;LET_DEF;LET_END_DEF;
    FST;SND;SOURCE_INDEXED_PUSH_PENDING] THEN
  STRUCT_CASES_TAC(ISPEC
   `source_actualCachedIndexedInstallStep fuel mode exclusive key pins i fe pending decl source_cachedEmpty`
    (cases "sum")) THEN ASM_REWRITE_TAC[SOURCE_BIND_INL;SOURCE_BIND_INR;
    distinctness "sum";injectivity "sum"] THEN ASM_MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_VALUE_COMMIT_ERROR = prove
 (`!decl exclusive key worker fe err fuel mode pins i pending.
   (!n.source_indexedFind worker n=source_indexedFind fe n) /\ source_andPinOk decl /\
   source_actualCachedValueStep exclusive key worker decl=SOME(INL err) ==>
   source_actualCachedIndexedInstallDecl fuel mode exclusive key pins(i,fe,pending)decl=INL(err,i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`decl:declaration`;`exclusive:kexpr->bool`;`key:kexpr->num->num`;
    `worker:source_indexed_env`;`fe:source_indexed_env`;
    `INL err:source_error+(constant_info#source_split_group)`;`fuel:num`;`mode:source_mode`;
    `pins:nat_pin_set list`;`i:num`;`pending:source_split_pending list`]
    SOURCE_ACTUAL_CACHED_VALUE_STEP_INSTALL) THEN ASM_REWRITE_TAC[SOURCE_BIND_INL] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_DECL;LET_DEF;LET_END_DEF;FST;SND] THEN
  STRUCT_CASES_TAC(ISPEC
   `source_actualCachedIndexedInstallStep fuel mode exclusive key pins i fe pending decl source_cachedEmpty`
    (cases "sum")) THEN ASM_REWRITE_TAC[SOURCE_BIND_INL;SOURCE_BIND_INR;
    distinctness "sum";injectivity "sum"] THEN ASM_MESON_TAC[]);;
let source_actual_cached_worker_value_theorems=[
 "SOURCE_ACTUAL_CACHED_VALUE_STEP_CONGRUENCE",SOURCE_ACTUAL_CACHED_VALUE_STEP_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_VALUE_BRANCH_NONE",SOURCE_ACTUAL_CACHED_VALUE_BRANCH_NONE;
 "SOURCE_ACTUAL_CACHED_VALUE_NONE_ORDINARY",SOURCE_ACTUAL_CACHED_VALUE_NONE_ORDINARY;
 "SOURCE_CACHED_DROP_VALUE_ALGEBRA",SOURCE_CACHED_DROP_VALUE_ALGEBRA;
 "SOURCE_ACTUAL_CACHED_VALUE_STEP_INSTALL",SOURCE_ACTUAL_CACHED_VALUE_STEP_INSTALL;
 "SOURCE_ACTUAL_CACHED_VALUE_COMMIT",SOURCE_ACTUAL_CACHED_VALUE_COMMIT;
 "SOURCE_ACTUAL_CACHED_VALUE_COMMIT_ERROR",SOURCE_ACTUAL_CACHED_VALUE_COMMIT_ERROR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED WORKER VALUE VERIFIED] %s\n%!" name)source_actual_cached_worker_value_theorems;;
