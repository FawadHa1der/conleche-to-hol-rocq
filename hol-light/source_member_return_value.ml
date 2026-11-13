(* Typed normalized returns determine an index in the prior-model index
   space, even though the actual checking judgment uses the installed model. *)
open Con_leche;;
open Source_member_index_fit;;
let SOURCE_MEMBER_RETURN_VALUE = prove
 (`!S cval env next out phi params np k ids iws X n body m ty xs.
   SetTheory S /\ m<k /\ getAppFn body=EFVar(np+m)ty /\ LENGTH xs=n /\
   source_spineFit S cval env phi params(ids m)
    (MAP(\a. interp S next out a phi
      (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X)))
      (MAP(source_readAt((np+k)+n))(getAppArgs body))) ==>
   interp S next out(source_readAt((np+k)+n)body)phi
     (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))=
    st_app S(X m)(source_indexValue S next out phi(iws m)
      (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))
      (MAP(source_readAt((np+k)+n))(getAppArgs body)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_INDEX_VALUE] THEN
  GEN_REWRITE_TAC(LAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
  REWRITE_TAC[SPINE_INTERP_APPS;SOURCE_READ_APP_ARGS] THEN
  SUBGOAL_THEN `interp S next out(getAppFn(source_readAt((np+k)+n)body))phi
    (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))=
    source_holeFamily S cval env phi params(ids m)(\ys. st_app S(X m)(source_tupW S(iws m)ys))` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_MEMBER_RETURN_HEAD THEN EXISTS_TAC `ty:kexpr` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_HOLE_FAMILY_APP THEN ASM_REWRITE_TAC[]);;
let SOURCE_TYPED_MEMBER_RETURN = prove
 (`!S cval env next out phi params np k ids iws X n body m ty xs s.
   SetTheory S /\ m<k /\ getAppFn body=EFVar(np+m)ty /\ LENGTH xs=n /\
   LENGTH(getAppArgs body)=LENGTH((ids:num->kexpr list)m) /\
   c_inTupleSpace(st_core S)(Level_eval phi s)k
     (\j. source_fieldTower S cval env phi params(iws j)(ids j))X /\
   source_gradedTy S next out phi
     (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))
     (source_readAt((np+k)+n)body) ==>
   st_mem S(source_indexValue S next out phi(iws m)
     (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))
     (MAP(source_readAt((np+k)+n))(getAppArgs body)))
     (source_fieldTower S cval env phi params(iws m)(ids m)) /\
   interp S next out(source_readAt((np+k)+n)body)phi
     (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))=
    st_app S(X m)(source_indexValue S next out phi(iws m)
      (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))
      (MAP(source_readAt((np+k)+n))(getAppArgs body)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_spineFit S cval env phi params(ids m)
    (MAP(\a. interp S next out a phi
      (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X)))
      (MAP(source_readAt((np+k)+n))(getAppArgs body)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_MEMBER_RETURN_INDEX_FIT THEN MAP_EVERY EXISTS_TAC[`ty:kexpr`;`s:klevel`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[SOURCE_FIELD_TOWER_MEMBERS] THEN
    EXISTS_TAC `MAP(\a. interp S next out a phi
      (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X)))
      (MAP(source_readAt((np+k)+n))(getAppArgs body))` THEN ASM_REWRITE_TAC[SOURCE_INDEX_VALUE];
    MATCH_MP_TAC SOURCE_MEMBER_RETURN_VALUE THEN EXISTS_TAC `ty:kexpr` THEN ASM_REWRITE_TAC[]]);;
let source_member_return_value_theorems=[
 "SOURCE_MEMBER_RETURN_VALUE",SOURCE_MEMBER_RETURN_VALUE;
 "SOURCE_TYPED_MEMBER_RETURN",SOURCE_TYPED_MEMBER_RETURN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE MEMBER RETURN VALUE VERIFIED] %s\n%!" name)source_member_return_value_theorems;;
