(* Exact stored-definition identity traversal; universe arity comes from grading. *)
open Con_leche;;
open Source_syntax;;
open Source_constants;;
open Spine_model;;
open Graded_kernel;;
open Source_claims;;
open Source_delta;;
open Source_prop_read;;
open Source_identity_syntax;;
open Source_identity_reduction;;
open Source_nat_reduction;;
let SOURCE_GET_D_MEMBER = prove
 (`!xs i d. i<LENGTH xs ==> MEM (source_getD xs i d) xs`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH; LT]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN MP_TAC(SPEC `i:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THEN
  ASM_SIMP_TAC[SOURCE_GET_D; LENGTH; NOT_SUC; PRE; LT_SUC; MEM]);;
let SOURCE_SPINE_LEAVES = prove
 (`!args f l. MEM l (source_fvarLeaves (mkAppN f args)) <=>
    MEM l (source_fvarLeaves f) \/ ?a. MEM a args /\ MEM l (source_fvarLeaves a)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[mkAppN; SOURCE_FVARLEAVES; MEM_APPEND; MEM] THEN MESON_TAC[]);;
let SOURCE_SPINE_ARG_SUB = prove
 (`!args f a. MEM a args ==> source_leavesSub a (mkAppN f args)`,
  REWRITE_TAC[SOURCE_LEAVES_SUB; SOURCE_SPINE_LEAVES] THEN MESON_TAC[]);;
let SOURCE_SPINE_CONSTANT_ARITY = prove
 (`!S cval env phi d e rho c us ci. getAppFn e=EConst c us /\ Env_find env c=SOME ci /\
    GradedDenoted S cval env (source_readAt d e) phi rho ==>
    LENGTH us=LENGTH (cv_lparams (toConstantVal ci))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedDenoted S cval env (source_readAt d (getAppFn e)) phi rho` MP_TAC THENL
   [MP_TAC(ISPECL [`MAP (source_readAt d) (getAppArgs e)`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
      `phi:kname->num`;`rho:num->V`;`source_readAt d (getAppFn e)`] GRADED_SPINE_INV) THEN
    ASM_REWRITE_TAC[GSYM SOURCE_READ_MKAPPN; MKAPPN_GETAPP] THEN MESON_TAC[];
    ASM_REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted] THEN ASM_MESON_TAC[injectivity "option"]]);;
let SOURCE_IDENTITY_ONE = prove
 (`!S cval env phi d e c us cv value hint k j. SetTheory S /\ GradedEnvModel S env cval /\
    source_closedWithParams (cv_lparams cv) value /\ getAppFn e=EConst c us /\
    Env_find env c=SOME (CIDefn cv value hint) /\ source_lamProj 0 value=SOME(k,j) /\ LENGTH(getAppArgs e)=k ==>
    source_redClaim S cval env phi d e (source_getD (getAppArgs e) (k-1-j) e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`value:kexpr`;`0`;`k:num`;`j:num`] SOURCE_LAMS_PROJECTION) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBST_ALL_TAC(SYM(ASSUME `(k:num)=n`)) THEN
  SUBGOAL_THEN `k-1-j<LENGTH (getAppArgs e)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LAST_INDEX_BOUND]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM (source_getD (getAppArgs e) (k-1-j) e) (getAppArgs e)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GET_D_MEMBER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SOURCE_RED_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ALL (source_frame d) (getAppArgs e)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN; MKAPPN_GETAPP]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[ALL_MEM]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_SPINE_ARG_SUB; MKAPPN_GETAPP]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (us:klevel list)=LENGTH (cv_lparams cv)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`e:kexpr`;`rho:num->V`;
      `c:kname`;`us:klevel list`;`CIDefn cv value hint`] SOURCE_SPINE_CONSTANT_ARITY) THEN ASM_REWRITE_TAC[toConstantVal]; ALL_TAC] THEN
  SUBGOAL_THEN `source_redClaim S cval env phi d e (source_getD (getAppArgs e) (k-1-j) e)` MP_TAC THENL
   [GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM MKAPPN_GETAPP] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_RED_TRANS THEN EXISTS_TAC `mkAppN (source_instantiateLevels (cv_lparams cv) us value) (getAppArgs e)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_RED_APPSPINE THEN MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`c:kname`;`us:klevel list`;`CIDefn cv value hint`;`value:kexpr`] SOURCE_CONSTANT_DELTA) THEN ASM_REWRITE_TAC[toConstantVal; const_value]; ALL_TAC] THEN
    SUBGOAL_THEN `source_getD (getAppArgs e) (k-1-j) e=source_getD (getAppArgs e) (k-1-j) (source_instantiateLevels (cv_lparams cv) us value)` SUBST1_TAC THENL
     [MATCH_MP_TAC SOURCE_GET_D_INDEPENDENT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`getAppArgs e`;`j:num`;`source_instantiateLevels (cv_lparams cv) us value`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`] SOURCE_LAMS_PROJECTED_RED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`k:num`;`value:kexpr`;`EBVar j`;`cv_lparams cv`;`us:klevel list`] SOURCE_LAMS_LEVELS) THEN
      ASM_REWRITE_TAC[SOURCE_INSTANTIATELEVELS];
      ASM_MESON_TAC[ALL_MEM; SOURCE_FRAME]];
    REWRITE_TAC[SOURCE_RED_CLAIM] THEN ASM_MESON_TAC[]]);;
let source_identity_match_case_tac : tactic = fun (asl,w as g) ->
  let tm=find_term (fun tm -> let h,args=strip_comb tm in
    is_const h && fst(dest_const h)="_MATCH" && length args=2) w in
  let scrutinee=hd(snd(strip_comb tm)) in
  let h,args=strip_comb scrutinee in
  let scrutinee=if is_const h && fst(dest_const h)="SOME" && length args=1 then hd args else scrutinee in
  let ty=type_of scrutinee in let ctor,args=dest_type ty in
  let ct = if ctor="option" then cases "option" else
           if ty=`:constant_info` then cases "constant_info" else
           if ty=`:kexpr` then cases "kexpr" else
           if ctor="prod" then PAIR_SURJECTIVE else failwith "identity match type" in
  (MP_TAC(ISPEC scrutinee ct) THEN
   DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN ASSUME_TAC))) g;;
let SOURCE_IDENTITY_BOUNDED = prove
 (`!fuel S cval env phi d e. SetTheory S /\ GradedEnvModel S env cval /\
    (!c cv value hint. Env_find env c=SOME(CIDefn cv value hint) ==> source_closedWithParams (cv_lparams cv) value) ==>
    source_redClaim S cval env phi d e (source_unwrapIdDefs env fuel e)`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_UNWRAP_ID_DEFS; SOURCE_RED_REFL]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_UNWRAP_ID_DEFS] THEN
  REPEAT(source_identity_match_case_tac THEN ASM_REWRITE_TAC[] THEN TRY(MATCH_ACCEPT_TAC SOURCE_RED_REFL)) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_RED_REFL] THEN
  (fun (asl,w as g) -> let middle=rand(rand w) in
    (MATCH_MP_TAC SOURCE_RED_TRANS THEN EXISTS_TAC middle) g) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_IDENTITY_ONE THEN ASM_MESON_TAC[]; ASM_MESON_TAC[]]);;
let source_identity_unwrap_theorems = [
 "SOURCE_GET_D_MEMBER",SOURCE_GET_D_MEMBER;
 "SOURCE_SPINE_LEAVES",SOURCE_SPINE_LEAVES;
 "SOURCE_SPINE_ARG_SUB",SOURCE_SPINE_ARG_SUB;
 "SOURCE_SPINE_CONSTANT_ARITY",SOURCE_SPINE_CONSTANT_ARITY;
 "SOURCE_IDENTITY_ONE",SOURCE_IDENTITY_ONE;
 "SOURCE_IDENTITY_BOUNDED",SOURCE_IDENTITY_BOUNDED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE IDENTITY UNWRAP VERIFIED] %s\n%!" name) source_identity_unwrap_theorems;;
