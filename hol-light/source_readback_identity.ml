(* A concrete restored prefix reconstructs its original valuation, including
   the untouched tail. No point-freeness assumption is used. *)
open Con_leche;;
open Source_partial_reading;;
open Source_hole_closing;;
open Source_member_holes;;
let SOURCE_PREFIX_FRAME_RECONSTRUCT = prove
 (`!d rho:num->V.
   source_consValues(list_of_seq(\i. rho(d-1-i))d)(source_dropFrame d rho)=rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
  ASM_CASES_TAC `i<d` THENL
   [MP_TAC(SPECL[`d:num`;`\j. (rho:num->V)(d-1-j)`;`source_dropFrame d(rho:num->V)`;`d-1-i`]
      SOURCE_CONS_VALUES_SEQ) THEN
    ASM_SIMP_TAC[SOURCE_LAST_INDEX_BOUND;SOURCE_HOLE_REVERSE_INDEX];
    MP_TAC(SPECL[`list_of_seq(\j. (rho:num->V)(d-1-j))d`;
      `source_dropFrame d(rho:num->V)`;`i-d`]SOURCE_CONS_VALUES_OUTER) THEN
    REWRITE_TAC[LENGTH_LIST_OF_SEQ;SOURCE_DROP_FRAME] THEN
    ASM_MESON_TAC[NOT_LT;SUB_ADD;ADD_SYM]]);;
let SOURCE_READBACK_FRAME_SELF = prove
 (`!S cval env phi f d rho.
   (!i. i<d ==> interp S cval env(source_readAt d(source_partialImage f i))phi rho=rho(d-1-i)) ==>
   source_readbackFrame S cval env phi f d d rho=rho`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_READBACK_FRAME] THEN
  SUBGOAL_THEN `list_of_seq(\i. interp S cval env(source_readAt d(source_partialImage f i))phi rho)d=
    list_of_seq(\i. (rho:num->V)(d-1-i))d` SUBST1_TAC THENL
   [REWRITE_TAC[LIST_EQ;LENGTH_LIST_OF_SEQ] THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ];
    REWRITE_TAC[SOURCE_PREFIX_FRAME_RECONSTRUCT]]);;
let source_readback_identity_theorems=[
 "SOURCE_PREFIX_FRAME_RECONSTRUCT",SOURCE_PREFIX_FRAME_RECONSTRUCT;
 "SOURCE_READBACK_FRAME_SELF",SOURCE_READBACK_FRAME_SELF];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE READBACK IDENTITY VERIFIED] %s\n%!" name)source_readback_identity_theorems;;
