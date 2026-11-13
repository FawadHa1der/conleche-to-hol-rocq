(* The normalized constructor return is read in the installed model, while
   its index telescope and carrier retain their prior-model definitions. *)
open Con_leche;;
open Source_typed_index_spine;;
open Source_member_return;;
open Source_curried_former;;
let SOURCE_CLOSE_APP_FN = prove
 (`!e d k. getAppFn(source_closeN d k e)=source_closeN d k(getAppFn e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CLOSEN;getAppFn] THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[getAppFn] THEN MESON_TAC[]);;
let SOURCE_READ_APP_FN = prove
 (`!d e. getAppFn(source_readAt d e)=source_readAt d(getAppFn e)`,
  REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSE_APP_FN]);;
let SOURCE_MEMBER_RETURN_HEAD = prove
 (`!S cval env next out phi params np k ids iws X n body m ty xs.
   m<k /\ getAppFn body=EFVar(np+m)ty /\ LENGTH xs=n ==>
   interp S next out(getAppFn(source_readAt((np+k)+n)body))phi
    (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))=
   source_holeFamily S cval env phi params(ids m)(\ys. st_app S(X m)(source_tupW S(iws m)ys))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_READ_APP_FN;SOURCE_READ_AT;SOURCE_CLOSEN] THEN
  SUBGOAL_THEN `np+m<(np+k)+n /\ ((np+k)+n)-1-(np+m)=LENGTH(xs:V list)+((np+k)-1-(np+m))`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_OFFSET_ADD;LT_ADD_LCANCEL] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[LTE_TRANS;LE_ADD;LT_ADD_LCANCEL];REWRITE_TAC[ADD_SYM]];ALL_TAC] THEN
  ASM_REWRITE_TAC[interp;ADD_CLAUSES;SOURCE_CONS_VALUES_OUTER;SOURCE_PUSHED_CTOR_FRAME] THEN
  REWRITE_TAC[GSYM(ASSUME `LENGTH(xs:V list)=n`);SOURCE_CONS_VALUES_OUTER] THEN
  MATCH_MP_TAC SOURCE_MEMBER_HOLES_AT THEN ASM_REWRITE_TAC[]);;
let SOURCE_MEMBER_RETURN_INDEX_FIT = prove
 (`!S cval env next out phi params np k ids iws X n body m ty xs s.
   SetTheory S /\ m<k /\ getAppFn body=EFVar(np+m)ty /\ LENGTH xs=n /\
   LENGTH(getAppArgs body)=LENGTH((ids:num->kexpr list)m) /\
   c_inTupleSpace(st_core S)(Level_eval phi s)k
     (\j. source_fieldTower S cval env phi params(iws j)(ids j))X /\
   source_gradedTy S next out phi
     (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))
     (source_readAt((np+k)+n)body) ==>
   source_spineFit S cval env phi params(ids m)
    (MAP(\a. interp S next out a phi
      (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X)))
      (MAP(source_readAt((np+k)+n))(getAppArgs body)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_SLOTS_TELESCOPE_FIT THEN
  MAP_EVERY EXISTS_TAC[
   `interp S next out(getAppFn(source_readAt((np+k)+n)body))phi
    (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))`;
   `\r:num->V. st_typeU S(Level_eval phi s)`] THEN
  ASM_REWRITE_TAC[LENGTH_MAP] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL[`getAppArgs(source_readAt((np+k)+n)body)`;`S:st_ops`;`next:kname->(kname->num)->V`;
     `out:kenv`;`phi:kname->num`;
     `source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X)`;
     `getAppFn(source_readAt((np+k)+n)body)`]GRADED_SPINE_INV) THEN
    ASM_REWRITE_TAC[MKAPPN_GETAPP;SOURCE_READ_APP_ARGS] THEN ASM_MESON_TAC[SOURCE_GRADEDTY];
    REWRITE_TAC[GSYM SOURCE_READ_APP_ARGS;GSYM SPINE_INTERP_APPS;MKAPPN_GETAPP] THEN
    ASM_MESON_TAC[SOURCE_GRADEDTY;ST_ISTY_NE_PT];
    SUBGOAL_THEN `interp S next out(getAppFn(source_readAt((np+k)+n)body))phi
      (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))=
      source_holeFamily S cval env phi params(ids m)(\ys. st_app S(X m)(source_tupW S(iws m)ys))` SUBST1_TAC THENL
     [MATCH_MP_TAC SOURCE_MEMBER_RETURN_HEAD THEN EXISTS_TAC `ty:kexpr` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `(\r:num->V. st_typeU S(Level_eval phi s))=(\r. interp S cval env(ESort s)phi r)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM;interp];ALL_TAC] THEN
    REWRITE_TAC[SOURCE_PI_FIELDS_READING] THEN MATCH_MP_TAC SOURCE_CANDIDATE_FORMER_MEMBER THEN
    MAP_EVERY EXISTS_TAC[`Level_eval phi s`;`k:num`] THEN ASM_REWRITE_TAC[]]);;
let source_member_index_fit_theorems=[
 "SOURCE_CLOSE_APP_FN",SOURCE_CLOSE_APP_FN;
 "SOURCE_READ_APP_FN",SOURCE_READ_APP_FN;
 "SOURCE_MEMBER_RETURN_HEAD",SOURCE_MEMBER_RETURN_HEAD;
 "SOURCE_MEMBER_RETURN_INDEX_FIT",SOURCE_MEMBER_RETURN_INDEX_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE MEMBER INDEX FIT VERIFIED] %s\n%!" name)source_member_index_fit_theorems;;
