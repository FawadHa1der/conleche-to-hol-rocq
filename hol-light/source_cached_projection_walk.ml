(* The executed projection builder's local expression memo is separate
   from CState. Cutoffs, shared-node validation, binder cursors and the
   returned memo of every child are retained. *)
open Con_leche;;
open Level_compare;;
open Source_expr_dag_memo;;
open Source_syntax;;
open Source_projection_syntax;;
open Source_nest_syntax;;
let SOURCE_INSTANTIATE1_LIFT_CUTOFF = prove
 (`!e value depth.source_bvarBound e<=depth ==> source_instantiate1Lift e value depth=e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_BVARBOUND;UC_MAX_LE;SOURCE_PRE_LE;SOURCE_INSTANTIATE1_LIFT;LE_0;LE_SUC_LT] THEN
  REPEAT(GEN_TAC ORELSE STRIP_TAC) THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[ARITH_RULE `i<d ==> ~(i=d) /\ ~(d<i)`]);;
let SOURCE_LIFT_ENTER = new_definition
 `source_liftEnter value exclusive key node depth rec memo=
   if source_bvarBound node<=depth then (node,memo)
   else if ~source_exprCompound node \/ exclusive node then rec memo
   else source_exprMemoShared key node depth rec memo`;;
let SOURCE_LIFT_ENTER_CORRECT = prove
 (`!value exclusive key node depth rec memo.
   source_exprMemoGood(\e d.source_instantiate1Lift e value d)memo /\
   source_exprResultOK(\e d.source_instantiate1Lift e value d)
    (source_instantiate1Lift node value depth)(rec memo) ==>
   source_exprResultOK(\e d.source_instantiate1Lift e value d)
    (source_instantiate1Lift node value depth)(source_liftEnter value exclusive key node depth rec memo)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LIFT_ENTER] THEN COND_CASES_TAC THENL
   [ASM_MESON_TAC[SOURCE_INSTANTIATE1_LIFT_CUTOFF;SOURCE_EXPR_RESULT_PAIR];ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(BETA_RULE(ISPEC `\e:kexpr d:num.source_instantiate1Lift e value d`
   SOURCE_EXPR_MEMO_SHARED_CORRECT)) THEN ASM_REWRITE_TAC[]);;
let SOURCE_CACHED_LIFT_WALK = new_recursive_definition expr_RECURSION
 `(!i value exclusive key d memo.source_cachedLiftWalk(EBVar i)value exclusive key d memo=
    ((if i=d then source_liftLoose d 0 value else if d<i then EBVar(i-1) else EBVar i),memo)) /\
  (!i ty value exclusive key d memo.source_cachedLiftWalk(EFVar i ty)value exclusive key d memo=(EFVar i ty,memo)) /\
  (!u value exclusive key d memo.source_cachedLiftWalk(ESort u)value exclusive key d memo=(ESort u,memo)) /\
  (!n us value exclusive key d memo.source_cachedLiftWalk(EConst n us)value exclusive key d memo=(EConst n us,memo)) /\
  (!f a value exclusive key d memo.source_cachedLiftWalk(EApp f a)value exclusive key d memo=
    source_exprRebuildTwo EApp
     (source_liftEnter value exclusive key f d(source_cachedLiftWalk f value exclusive key d))
     (source_liftEnter value exclusive key a d(source_cachedLiftWalk a value exclusive key d))memo) /\
  (!ty body value exclusive key d memo.source_cachedLiftWalk(ELam ty body)value exclusive key d memo=
    source_exprRebuildTwo ELam
     (source_liftEnter value exclusive key ty d(source_cachedLiftWalk ty value exclusive key d))
     (source_liftEnter value exclusive key body(SUC d)(source_cachedLiftWalk body value exclusive key(SUC d)))memo) /\
  (!ty body value exclusive key d memo.source_cachedLiftWalk(EForall ty body)value exclusive key d memo=
    source_exprRebuildTwo EForall
     (source_liftEnter value exclusive key ty d(source_cachedLiftWalk ty value exclusive key d))
     (source_liftEnter value exclusive key body(SUC d)(source_cachedLiftWalk body value exclusive key(SUC d)))memo) /\
  (!ty val body value exclusive key d memo.source_cachedLiftWalk(ELet ty val body)value exclusive key d memo=
    source_exprRebuildThree ELet
     (source_liftEnter value exclusive key ty d(source_cachedLiftWalk ty value exclusive key d))
     (source_liftEnter value exclusive key val d(source_cachedLiftWalk val value exclusive key d))
     (source_liftEnter value exclusive key body(SUC d)(source_cachedLiftWalk body value exclusive key(SUC d)))memo) /\
  (!l value exclusive key d memo.source_cachedLiftWalk(ELit l)value exclusive key d memo=(ELit l,memo)) /\
  (!sn field sub value exclusive key d memo.source_cachedLiftWalk(EProj sn field sub)value exclusive key d memo=
    source_exprRebuildOne(EProj sn field)
     (source_liftEnter value exclusive key sub d(source_cachedLiftWalk sub value exclusive key d))memo)`;;
let SOURCE_CACHED_LIFT_WALK_CORRECT = prove
 (`!e value exclusive key depth memo.
   source_exprMemoGood(\node d.source_instantiate1Lift node value d)memo ==>
   source_exprResultOK(\node d.source_instantiate1Lift node value d)
    (source_instantiate1Lift e value depth)(source_cachedLiftWalk e value exclusive key depth memo)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[SOURCE_CACHED_LIFT_WALK;SOURCE_INSTANTIATE1_LIFT] THEN
    ASM_MESON_TAC[SOURCE_EXPR_RESULT_PAIR];
    REPEAT STRIP_TAC THEN REWRITE_TAC[SOURCE_CACHED_LIFT_WALK;SOURCE_INSTANTIATE1_LIFT] THEN
    ASM_MESON_TAC[SOURCE_EXPR_RESULT_PAIR];
    REPEAT STRIP_TAC THEN REWRITE_TAC[SOURCE_CACHED_LIFT_WALK;SOURCE_INSTANTIATE1_LIFT] THEN
    ASM_MESON_TAC[SOURCE_EXPR_RESULT_PAIR];
    REPEAT STRIP_TAC THEN REWRITE_TAC[SOURCE_CACHED_LIFT_WALK;SOURCE_INSTANTIATE1_LIFT] THEN
    ASM_MESON_TAC[SOURCE_EXPR_RESULT_PAIR];
    REPEAT STRIP_TAC THEN REWRITE_TAC[SOURCE_CACHED_LIFT_WALK;SOURCE_INSTANTIATE1_LIFT] THEN
    MATCH_MP_TAC SOURCE_EXPR_REBUILD_TWO_CORRECT THEN ASM_MESON_TAC[SOURCE_LIFT_ENTER_CORRECT];
    REPEAT STRIP_TAC THEN REWRITE_TAC[SOURCE_CACHED_LIFT_WALK;SOURCE_INSTANTIATE1_LIFT] THEN
    MATCH_MP_TAC SOURCE_EXPR_REBUILD_TWO_CORRECT THEN ASM_MESON_TAC[SOURCE_LIFT_ENTER_CORRECT];
    REPEAT STRIP_TAC THEN REWRITE_TAC[SOURCE_CACHED_LIFT_WALK;SOURCE_INSTANTIATE1_LIFT] THEN
    MATCH_MP_TAC SOURCE_EXPR_REBUILD_TWO_CORRECT THEN ASM_MESON_TAC[SOURCE_LIFT_ENTER_CORRECT];
    REPEAT STRIP_TAC THEN REWRITE_TAC[SOURCE_CACHED_LIFT_WALK;SOURCE_INSTANTIATE1_LIFT] THEN
    MATCH_MP_TAC SOURCE_EXPR_REBUILD_THREE_CORRECT THEN ASM_MESON_TAC[SOURCE_LIFT_ENTER_CORRECT];
    REPEAT STRIP_TAC THEN REWRITE_TAC[SOURCE_CACHED_LIFT_WALK;SOURCE_INSTANTIATE1_LIFT] THEN
    ASM_MESON_TAC[SOURCE_EXPR_RESULT_PAIR];
    REPEAT STRIP_TAC THEN REWRITE_TAC[SOURCE_CACHED_LIFT_WALK;SOURCE_INSTANTIATE1_LIFT] THEN
    MATCH_MP_TAC SOURCE_EXPR_REBUILD_ONE_CORRECT THEN ASM_MESON_TAC[SOURCE_LIFT_ENTER_CORRECT]]);;
let SOURCE_CACHED_INSTANTIATE1_LIFT = new_definition
 `source_cachedInstantiate1Lift exclusive key e value depth=
   if source_bvarBound e<=depth then e else FST(source_cachedLiftWalk e value exclusive key depth NONE)`;;
let SOURCE_CACHED_INSTANTIATE1_LIFT_SPEC = prove
 (`!exclusive key e value depth.
   source_cachedInstantiate1Lift exclusive key e value depth=source_instantiate1Lift e value depth`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INSTANTIATE1_LIFT] THEN COND_CASES_TAC THEN
  ASM_MESON_TAC[SOURCE_INSTANTIATE1_LIFT_CUTOFF;SOURCE_CACHED_LIFT_WALK_CORRECT;
   SOURCE_EXPR_MEMO_EMPTY_GOOD;SOURCE_EXPR_RESULT_OK]);;
let SOURCE_CACHED_INST_PIS_AT_LIFT = new_recursive_definition list_RECURSION
 `(!exclusive key e.source_cachedInstPisAtLift [] exclusive key e=SOME e) /\
  (!a args exclusive key e.source_cachedInstPisAtLift(CONS a args)exclusive key e=
   match e with EForall dom body ->
    source_cachedInstPisAtLift args exclusive key(source_cachedInstantiate1Lift exclusive key body a 0)
   | _ -> NONE)`;;
let SOURCE_CACHED_INST_PIS_AT_LIFT_SPEC = prove
 (`!args exclusive key e.source_cachedInstPisAtLift args exclusive key e=source_instPisAtLift args e`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CACHED_INST_PIS_AT_LIFT;SOURCE_INST_PIS_AT_LIFT];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_INST_PIS_AT_LIFT;SOURCE_INST_PIS_AT_LIFT;SOURCE_CACHED_INSTANTIATE1_LIFT_SPEC]);;
let SOURCE_CACHED_PROJ_BODIES_GO = new_recursive_definition num_RECURSION
 `(!exclusive key t i e.source_cachedProjBodiesGo 0 exclusive key t i e=SOME []) /\
  (!n exclusive key t i e.source_cachedProjBodiesGo(SUC n)exclusive key t i e=
   match e with EForall dom body -> source_optionMap(CONS dom)
    (source_cachedProjBodiesGo n exclusive key t(SUC i)
     (source_cachedInstantiate1Lift exclusive key body(source_structProjArgP t i)0)) | _ -> NONE)`;;
let SOURCE_CACHED_PROJ_BODIES_GO_SPEC = prove
 (`!n exclusive key t i e.source_cachedProjBodiesGo n exclusive key t i e=source_structProjBodiesGo t n i e`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CACHED_PROJ_BODIES_GO;SOURCE_STRUCT_PROJ_BODIES_GO];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PROJ_BODIES_GO;SOURCE_STRUCT_PROJ_BODIES_GO;SOURCE_CACHED_INSTANTIATE1_LIFT_SPEC]);;
let SOURCE_CACHED_PROJ_BODIES = new_definition
 `source_cachedProjBodies exclusive key t np nf cty=
   source_optionBind(source_cachedInstPisAtLift(source_structProjPs np)exclusive key cty)
    (source_cachedProjBodiesGo nf exclusive key t 0)`;;
let SOURCE_CACHED_PROJ_BODIES_SPEC = prove
 (`!exclusive key t np nf cty.source_cachedProjBodies exclusive key t np nf cty=source_structProjBodies t np nf cty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_PROJ_BODIES;SOURCE_STRUCT_PROJ_BODIES;
   SOURCE_CACHED_INST_PIS_AT_LIFT_SPEC] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM;SOURCE_CACHED_PROJ_BODIES_GO_SPEC]);;
let source_cached_projection_walk_theorems=[
 "SOURCE_INSTANTIATE1_LIFT_CUTOFF",SOURCE_INSTANTIATE1_LIFT_CUTOFF;
 "SOURCE_LIFT_ENTER_CORRECT",SOURCE_LIFT_ENTER_CORRECT;
 "SOURCE_CACHED_LIFT_WALK_CORRECT",SOURCE_CACHED_LIFT_WALK_CORRECT;
 "SOURCE_CACHED_INSTANTIATE1_LIFT_SPEC",SOURCE_CACHED_INSTANTIATE1_LIFT_SPEC;
 "SOURCE_CACHED_INST_PIS_AT_LIFT_SPEC",SOURCE_CACHED_INST_PIS_AT_LIFT_SPEC;
 "SOURCE_CACHED_PROJ_BODIES_GO_SPEC",SOURCE_CACHED_PROJ_BODIES_GO_SPEC;
 "SOURCE_CACHED_PROJ_BODIES_SPEC",SOURCE_CACHED_PROJ_BODIES_SPEC];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED PROJECTION WALK VERIFIED] %s\n%!" name)source_cached_projection_walk_theorems;;
