(* Constructor and index-sort stages from SumInstall and BlockInstall. *)
open Con_leche;;
open Level_compare;;
open Source_list_inst;;
open Source_inference;;
open Source_quick;;
open Source_declaration_checks;;
open Source_block_shape;;
open Source_block_telescope;;
let SOURCE_DROP = new_recursive_definition list_RECURSION
 `(!n. source_drop n([]:A list)=[]) /\
  (!h:A. !t n. source_drop n(CONS h t)=if n=0 then CONS h t else source_drop(n-1)t)`;;
let SOURCE_STRUCT_PS = new_definition
 `source_structPsAt off np=MAP(\k. EBVar(off+np-1-k))(list_of_seq I np)`;;
let SOURCE_CTOR_RESID_OK = new_definition
 `source_structCtorResidOk t lps np off ni body <=>
  getAppFn body=EConst t(MAP LParam lps) /\ LENGTH(getAppArgs body)=np+ni /\
  source_take np(getAppArgs body)=source_structPsAt off np`;;
let SOURCE_CHECK_FIELD_SORTS = new_recursive_definition num_RECURSION
 `(!r env isProp large s np fvs idxArgs. source_checkStructFieldSortsI r env isProp large s np fvs idxArgs 0=INR []) /\
  (!j r env isProp large s np fvs idxArgs. source_checkStructFieldSortsI r env isProp large s np fvs idxArgs(SUC j)=
   source_bind(source_unwrap SourceInternal SourceFieldIndex(source_nthOption fvs j))(\fv.
   source_bind(source_call_infer r env(np+j)(source_fvarTypeD fv))(\ty.
   source_bind(source_ensureSort r env(np+j)ty)(\u.
   source_bind(if ~isProp then source_bind(source_liftFueled SourceFieldUniverse(uc_leq u s))
       (\ok. source_guard ok SourceInvalid SourceFieldUniverse)
     else if large then source_guard(uc_equiv u LZero=SOME T \/ MEM fv idxArgs)SourceInvalid SourceLargePropElimination else INR T)(\unused.
   source_bind(source_checkStructFieldSortsI r env isProp large s np fvs idxArgs j)(\us. INR(APPEND us[u])))))))`;;
let SOURCE_CHECK_SUM_CTOR = new_definition
 `source_checkSumCtor r env0 env t lps np ni resSort isProp large cv nf cvTa=
  source_bind(source_checkConstantVal r env cv)(\unused.
  source_bind(source_unwrap SourceUnsupported SourceCtorTelescope(source_stripPis(np+nf)(cv_type cv)))(\cb.
  source_bind(source_guard(source_structCtorResidOk t lps np nf ni(SND cb))SourceInvalid SourceCtorReturn)(\unused.
  source_bind(source_unwrap SourceUnsupported SourceCtorTelescope(source_openPisAtFvars np(cv_type cv)0))(\cq.
  source_bind(source_unwrap SourceUnsupported SourceFormerTelescope(source_openPisAtFvars np(cv_type cvTa)0))(\tq.
  source_bind(source_checkDomsAt r env SourceUnsupported 0(FST cq)(MAP source_fvarTypeD(FST tq))np)(\unused.
  source_bind(source_unwrap SourceUnsupported SourceCtorTelescope(source_openPisAtFvars nf(SND cq)np))(\xq.
  source_bind(source_guard(getAppFn(SND xq)=EConst t(MAP LParam lps) /\
    source_take np(getAppArgs(SND xq))=FST cq /\ LENGTH(getAppArgs(SND xq))=np+ni)SourceUnsupported SourceCtorOpenReturn)(\unused.
  source_bind(source_guard(ALL(\x. source_constsResolve env0(source_fvarTypeD x))(FST xq))SourceUnsupported SourceFieldResolution)(\unused.
  source_bind(source_guard(ALL(source_constsResolve env0)(source_drop np(getAppArgs(SND xq))))SourceInvalid SourceIndexResolution)(\unused.
  source_bind(source_checkStructFieldSortsI r env isProp large resSort np(FST xq)(source_drop np(getAppArgs(SND xq)))nf)
    (\sorts. INR(cv,sorts))))))))))))`;;
let SOURCE_CHECK_SUM_CTORS = new_recursive_definition list_RECURSION
 `(!r env0 env t lps np ni resSort isProp large cvTa. source_checkSumCtors r env0 env t lps np ni resSort isProp large cvTa []=INR([],[])) /\
  (!c rest r env0 env t lps np ni resSort isProp large cvTa. source_checkSumCtors r env0 env t lps np ni resSort isProp large cvTa(CONS c rest)=
   source_bind(source_checkSumCtor r env0 env t lps np ni resSort isProp large(FST c)(SND c)cvTa)(\q.
   source_bind(source_checkSumCtors r env0 env t lps np ni resSort isProp large cvTa rest)(\qs.
    INR(CONS(FST q,SND c)(FST qs),CONS(SND q)(SND qs)))))`;;
let SOURCE_CHECK_BLOCK_CTORS = new_recursive_definition list_RECURSION
 `(!r env0 env p. source_checkBlockCtors r env0 env p []=INR([],[])) /\
  (!m rest r env0 env p. source_checkBlockCtors r env0 env p(CONS m rest)=
   source_bind(source_checkSumCtors r env0 env(cv_name(source_ms_cvT(FST m)))(source_blockLps p)(source_bs_nP p)
    (source_ms_nIdx(FST m))(source_bs_resSort p)(source_bs_isProp p)(source_bs_large p)(SND m)(source_ms_ctors(FST m)))(\q.
   source_bind(source_checkBlockCtors r env0 env p rest)(\qs. INR(CONS(FST q)(FST qs),CONS(SND q)(SND qs)))))`;;
let SOURCE_CHECK_BLOCK_IDX_SORTS = new_recursive_definition list_RECURSION
 `(!r env p. source_checkBlockIdxSorts r env p []=INR []) /\
  (!m rest r env p. source_checkBlockIdxSorts r env p(CONS m rest)=
   source_bind(source_unwrap SourceInternal SourceFormerTelescope(source_openPisAtFvars(source_bs_nP p+source_ms_nIdx(FST m))(cv_type(SND m))0))(\tq.
   source_bind(source_checkStructFieldSortsI r env T F(source_bs_resSort p)(source_bs_nP p)
    (source_drop(source_bs_nP p)(FST tq))[](source_ms_nIdx(FST m)))(\sorts.
   source_bind(source_checkBlockIdxSorts r env p rest)(\qs. INR(CONS sorts qs)))))`;;
let SOURCE_DROP_LENGTH = prove
 (`!xs:A list. !n. LENGTH(source_drop n xs)=LENGTH xs-n`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_DROP;LENGTH;SUB_0] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_DROP;LENGTH;SUB_0;SUB_SUC;SUC_SUB1;NOT_SUC]);;
let SOURCE_FIELD_SORTS_LENGTH = prove
 (`!n r env prop large s np fvs idxArgs us. source_checkStructFieldSortsI r env prop large s np fvs idxArgs n=INR us ==> LENGTH us=n`,
  INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_FIELD_SORTS;SOURCE_BIND_SUCCESS;injectivity "sum"] THENL
   [MESON_TAC[LENGTH]; REPEAT GEN_TAC THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `LENGTH(x'''' :klevel list)=n` ASSUME_TAC THENL
     [ASM_MESON_TAC[];
      ONCE_REWRITE_TAC[GSYM(ASSUME `APPEND (x'''':klevel list) [x'']=us`)] THEN
      ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD1;ADD_CLAUSES]]]);;
let SOURCE_SUM_CTOR_PRESERVES = prove
 (`!r env0 env t lps np ni s prop large cv nf cvTa q.
   source_checkSumCtor r env0 env t lps np ni s prop large cv nf cvTa=INR q ==> FST q=cv /\ LENGTH(SND q)=nf`,
  REWRITE_TAC[SOURCE_CHECK_SUM_CTOR;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[FST;SND] THEN
  FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP SOURCE_FIELD_SORTS_LENGTH));;
let SOURCE_SUM_CTORS_PRESERVES = prove
 (`!cs r env0 env t lps np ni s prop large cvTa qs.
   source_checkSumCtors r env0 env t lps np ni s prop large cvTa cs=INR qs ==>
   FST qs=cs /\ LENGTH(SND qs)=LENGTH cs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_SUM_CTORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THENL
   [MESON_TAC[FST;SND;LENGTH];
    REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `q:constant_val#klevel list`
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `rest:(constant_val#num)list#(klevel list)list` STRIP_ASSUME_TAC))) THEN
    POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `FST(rest:(constant_val#num)list#(klevel list)list)=t /\ LENGTH(SND rest)=LENGTH t` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[];
      SUBGOAL_THEN `FST(q:constant_val#klevel list)=FST(h:constant_val#num)` ASSUME_TAC THENL
       [ASM_MESON_TAC[SOURCE_SUM_CTOR_PRESERVES]; ASM_REWRITE_TAC[FST;SND;LENGTH;PAIR]]]]);;
let SOURCE_BLOCK_CTORS_LENGTH = prove
 (`!members r env0 env p q. source_checkBlockCtors r env0 env p members=INR q ==>
   LENGTH(FST q)=LENGTH members /\ LENGTH(SND q)=LENGTH members`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_CTORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[FST;SND;LENGTH] THEN ASM_MESON_TAC[]);;
let SOURCE_BLOCK_IDX_LENGTH = prove
 (`!members r env p qs. source_checkBlockIdxSorts r env p members=INR qs ==> LENGTH qs=LENGTH members`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_IDX_SORTS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[LENGTH] THEN ASM_MESON_TAC[]);;
let SOURCE_FIELD_SORTS_BOUNDS = prove
 (`!n r env large s np fvs idxArgs us. source_checkStructFieldSortsI r env F large s np fvs idxArgs n=INR us ==>
   ALL(\u. uc_leq u s=SOME T)us`,
  INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_FIELD_SORTS;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[ALL_APPEND;ALL] THEN ASM_MESON_TAC[SOURCE_LIFT_FUELED_TRUE]);;
let SOURCE_FIELD_SORTS_EVAL_BOUND = prove
 (`!n r env large s np fvs idxArgs us phi.
   source_checkStructFieldSortsI r env F large s np fvs idxArgs n=INR us ==>
   ALL(\u. Level_eval phi u<=Level_eval phi s)us`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`;`r:source_calls`;`env:kenv`;`large:bool`;`s:klevel`;`np:num`;`fvs:kexpr list`;`idxArgs:kexpr list`;`us:klevel list`] SOURCE_FIELD_SORTS_BOUNDS) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[UC_LEQ_SOUND]);;
let source_block_constructors_theorems = [
 "SOURCE_FIELD_SORTS_BOUNDS",SOURCE_FIELD_SORTS_BOUNDS;
 "SOURCE_FIELD_SORTS_EVAL_BOUND",SOURCE_FIELD_SORTS_EVAL_BOUND;
 "SOURCE_DROP_LENGTH",SOURCE_DROP_LENGTH;
 "SOURCE_FIELD_SORTS_LENGTH",SOURCE_FIELD_SORTS_LENGTH;
 "SOURCE_SUM_CTOR_PRESERVES",SOURCE_SUM_CTOR_PRESERVES;
 "SOURCE_SUM_CTORS_PRESERVES",SOURCE_SUM_CTORS_PRESERVES;
 "SOURCE_BLOCK_CTORS_LENGTH",SOURCE_BLOCK_CTORS_LENGTH;
 "SOURCE_BLOCK_IDX_LENGTH",SOURCE_BLOCK_IDX_LENGTH];;
let () = List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK CONSTRUCTORS VERIFIED] %s\n%!" name)source_block_constructors_theorems;;
