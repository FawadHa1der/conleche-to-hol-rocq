(* Stored former and constructor scopes are read from their actual constant
   validation calls, including the normalized former telescope branch. *)
open Con_leche;;
open Source_former_checked;;
open Source_former_items;;
open Source_value_scope;;
open Source_block_constructors;;
open Source_block_iota_scopes;;
let SOURCE_SCOPE_SAME_CONSTS = prove
 (`!env out. env_consts out=env_consts env ==> (source_envScoped out <=> source_envScoped env)`,
  REWRITE_TAC[SOURCE_ENV_SCOPED;ENV_FIND] THEN MESON_TAC[]);;
let SOURCE_INDS_DECL_SCOPE = prove
 (`!cvs p isRec i env. source_envScoped env /\ ALL(\cv. source_closedWithParams(cv_lparams cv)(cv_type cv))cvs ==>
   source_envScoped(source_consBlockInds p isRec cvs i env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_INDS;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_SCOPE_CONS THEN ASM_REWRITE_TAC[SOURCE_CONSTANT_SCOPED;toConstantVal;const_value;distinctness "option"]);;
let SOURCE_CHECKED_FORMERS_DECL_SCOPE = prove
 (`!r env p isRec out cvs p1. source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==>
   ALL(\cv. source_closedWithParams(cv_lparams cv)(cv_type cv))cvs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM ALL_EL] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_nthOption(cvs:constant_val list)j=SOME(EL j cvs)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
   `cvs:constant_val list`;`p1:source_block_shape`;`j:num`;`EL j(cvs:constant_val list)`]SOURCE_BLOCK_INDS_INDEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ms:source_member_shape`(X_CHOOSE_THEN `s:klevel` STRIP_ASSUME_TAC)) THEN
  ASM_MESON_TAC[SOURCE_BLOCK_FORMER_CHECKED;SOURCE_CHECK_CONSTANT_SCOPE]);;
let SOURCE_CHECK_BLOCK_INDS_DECL_SCOPE = prove
 (`!r env p isRec out cvs p1. source_envScoped env /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==>
   source_envScoped out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\cv. source_closedWithParams(cv_lparams cv)(cv_type cv))cvs` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECKED_FORMERS_DECL_SCOPE];ALL_TAC] THEN
  UNDISCH_TAC `source_checkBlockInds r env p isRec=INR(out,cvs,p1)` THEN
  REWRITE_TAC[SOURCE_BLOCK_INDS_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_INDS_DECL_SCOPE THEN ASM_MESON_TAC[]);;
let SOURCE_SUM_CTOR_DECL_SCOPE = prove
 (`!r env0 env t lps np ni s prop large cv nf cvTa q.
   source_checkSumCtor r env0 env t lps np ni s prop large cv nf cvTa=INR q ==>
   source_closedWithParams(cv_lparams(FST q))(cv_type(FST q))`,
  REWRITE_TAC[SOURCE_CHECK_SUM_CTOR;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[FST] THEN
  ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_UNIT;SOURCE_CHECK_CONSTANT_SCOPE]);;
let SOURCE_SUM_CTORS_DECL_SCOPE = prove
 (`!cs r env0 env t lps np ni s prop large cvTa qs.
   source_checkSumCtors r env0 env t lps np ni s prop large cvTa cs=INR qs ==>
   ALL(\c. source_closedWithParams(cv_lparams(FST c))(cv_type(FST c)))(FST qs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_SUM_CTORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[FST;ALL] THEN
  ASM_MESON_TAC[SOURCE_SUM_CTOR_DECL_SCOPE]);;
let SOURCE_BLOCK_CTORS_DECL_SCOPE = prove
 (`!members r env0 env p q. source_checkBlockCtors r env0 env p members=INR q ==>
   ALL(ALL(\c. source_closedWithParams(cv_lparams(FST c))(cv_type(FST c))))(FST q)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_CTORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[FST;ALL] THEN CONJ_TAC THENL
   [(fun ((asl,w)as goal)->
     let parts th=let l,z=dest_eq(concl th) in let f,ra=strip_comb l in
      if fst(dest_const f)="source_checkSumCtors" then ra,rand z else failwith "ctor run" in
     let ra,qs=parts(List.find(fun th->can parts th)(List.map snd asl)) in
     MATCH_MP_TAC(SPECL([List.nth ra 11]@List.init 11(List.nth ra)@[qs])SOURCE_SUM_CTORS_DECL_SCOPE)goal) THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;
let SOURCE_INSTALL_SUM_CTORS_DECL_SCOPE = prove
 (`!cs np env. source_envScoped env /\ ALL(\c. source_closedWithParams(cv_lparams(FST c))(cv_type(FST c)))cs ==>
   source_envScoped(source_consSumCtors np cs env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_SUM_CTORS;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_SCOPE_CONS THEN
  ASM_REWRITE_TAC[SOURCE_CONSTANT_SCOPED;toConstantVal;const_value;distinctness "option"]);;
let SOURCE_INSTALL_BLOCK_CTORS_DECL_SCOPE = prove
 (`!css np env. source_envScoped env /\ ALL(ALL(\c. source_closedWithParams(cv_lparams(FST c))(cv_type(FST c))))css ==>
   source_envScoped(source_consBlockCtors np css env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_CTORS;ALL] THEN ASM_MESON_TAC[SOURCE_INSTALL_SUM_CTORS_DECL_SCOPE]);;
let source_block_decl_scope_theorems=[
 "SOURCE_SCOPE_SAME_CONSTS",SOURCE_SCOPE_SAME_CONSTS;
 "SOURCE_INDS_DECL_SCOPE",SOURCE_INDS_DECL_SCOPE;
 "SOURCE_CHECKED_FORMERS_DECL_SCOPE",SOURCE_CHECKED_FORMERS_DECL_SCOPE;
 "SOURCE_CHECK_BLOCK_INDS_DECL_SCOPE",SOURCE_CHECK_BLOCK_INDS_DECL_SCOPE;
 "SOURCE_SUM_CTOR_DECL_SCOPE",SOURCE_SUM_CTOR_DECL_SCOPE;
 "SOURCE_SUM_CTORS_DECL_SCOPE",SOURCE_SUM_CTORS_DECL_SCOPE;
 "SOURCE_BLOCK_CTORS_DECL_SCOPE",SOURCE_BLOCK_CTORS_DECL_SCOPE;
 "SOURCE_INSTALL_SUM_CTORS_DECL_SCOPE",SOURCE_INSTALL_SUM_CTORS_DECL_SCOPE;
 "SOURCE_INSTALL_BLOCK_CTORS_DECL_SCOPE",SOURCE_INSTALL_BLOCK_CTORS_DECL_SCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK DECL SCOPE VERIFIED] %s\n%!" name)source_block_decl_scope_theorems;;
