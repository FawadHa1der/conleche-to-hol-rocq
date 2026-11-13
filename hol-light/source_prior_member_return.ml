(* The checked returned type is the original carrier at its original index. *)
open Con_leche;;
open Source_return_reading;;
let SOURCE_TYPED_MEMBER_RETURN_PRIOR = prove
 (`!S cval env next out phi params np k ids iws X n body m ty xs s.
   SetTheory S /\ source_retainedNames cval env next out /\ source_nestResHead body /\
   source_returnNames env 0 body /\ m<k /\ getAppFn body=EFVar(np+m)ty /\ LENGTH xs=n /\
   LENGTH(getAppArgs body)=LENGTH((ids:num->kexpr list)m) /\
   c_inTupleSpace(st_core S)(Level_eval phi s)k
     (\j. source_fieldTower S cval env phi params(iws j)(ids j))X /\
   source_gradedTy S next out phi
     (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))
     (source_readAt((np+k)+n)body) ==>
   st_mem S(source_indexValue S cval env phi(iws m)
     (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))
     (MAP(source_readAt((np+k)+n))(getAppArgs body)))
     (source_fieldTower S cval env phi params(iws m)(ids m)) /\
   interp S next out(source_readAt((np+k)+n)body)phi
     (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))=
    st_app S(X m)(source_indexValue S cval env phi(iws m)
      (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))
      (MAP(source_readAt((np+k)+n))(getAppArgs body)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SOURCE_TYPED_MEMBER_RETURN) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_indexValue S next out phi(iws m)
    (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))
    (MAP(source_readAt((np+k)+n))(getAppArgs body))=
   source_indexValue S cval env phi(iws m)
    (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))
    (MAP(source_readAt((np+k)+n))(getAppArgs body))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RETURN_INDEX_RETAINED THEN ASM_REWRITE_TAC[];ASM_REWRITE_TAC[]]);;
let source_prior_member_return_theorems=["SOURCE_TYPED_MEMBER_RETURN_PRIOR",SOURCE_TYPED_MEMBER_RETURN_PRIOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PRIOR MEMBER RETURN VERIFIED] %s\n%!" name)source_prior_member_return_theorems;;
