(* Read a constructor result in the concrete block-member valuation. The
   member's curried hole value is constructed from its indexed carrier. *)
open Con_leche;;
open Source_syntax;;
open Source_hole_spines;;
open Source_hole_values;;
open Source_tuple_values;;
open Source_guarded_towers;;
open Source_pushed_ctor_values;;
open Source_ctor_return;;
open Source_member_holes;;
let SOURCE_CONCRETE_RETURN_READING = prove
 (`!S cval env phi params np k ids iws X n body m ty xs.
   SetTheory S /\ m<k /\ getAppFn body=EFVar(np+m)ty /\ LENGTH xs=n /\
   source_spineFit S cval env phi params(ids m)
    (MAP(\a. interp S cval env a phi(source_consValues xs
      (source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X)))
      (MAP(source_readAt((np+k)+n))(getAppArgs body))) ==>
   interp S cval env(source_readAt((np+k)+n)body)phi
     (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))=
    st_app S(X m)(source_indexValue S cval env phi(iws m)
      (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))
      (MAP(source_readAt((np+k)+n))(getAppArgs body)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_INDEX_VALUE] THEN
  MATCH_MP_TAC SOURCE_RETURN_MEMBER_READING THEN
  MAP_EVERY EXISTS_TAC[`np+m`;`ty:kexpr`;`params:num->V`;`(ids:num->kexpr list)m`] THEN
  ASM_REWRITE_TAC[LT_ADD_LCANCEL;SOURCE_PUSHED_CTOR_FRAME] THEN
  MATCH_MP_TAC SOURCE_MEMBER_HOLES_AT THEN ASM_REWRITE_TAC[]);;
let source_member_return_theorems = ["SOURCE_CONCRETE_RETURN_READING",SOURCE_CONCRETE_RETURN_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE MEMBER RETURN VERIFIED] %s\n%!" name)source_member_return_theorems;;
