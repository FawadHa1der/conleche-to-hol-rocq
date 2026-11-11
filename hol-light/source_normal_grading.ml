(* The complete normalized telescope is graded, using its actual field
   contexts and its result context after every fitting field assignment. *)
open Con_leche;;
open Source_context;;
open Source_block_shape;;
open Source_hole_spines;;
open Source_type_context;;
open Source_normal_fields;;
open Source_normal_tail;;
let SOURCE_GOOD_TELESCOPE_GRADED = prove
 (`!fs S cval env phi rho body. SetTheory S /\ source_goodFields S cval env phi rho fs /\
   (!xs. source_spineFit S cval env phi rho fs xs ==>
    source_gradedTy S cval env phi(source_consValues xs rho)body) ==>
   source_gradedTy S cval env phi rho(source_mkPis fs body)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_MK_PIS] THEN MESON_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_CONS_VALUES];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GOOD_FIELDS] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x. st_mem S x(interp S cval env h phi rho) ==>
      source_gradedTy S cval env phi(vpush x rho)(source_mkPis t body)` ASSUME_TAC THENL
     [X_GEN_TAC `x:V` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[SOURCE_SPINE_FIT_CONS;SOURCE_CONS_VALUES];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_MK_PIS;SOURCE_GRADEDTY;GradedDenoted;interp;ST_ISTY_PIV] THEN
    ASM_MESON_TAC[SOURCE_GRADEDTY]]);;
let SOURCE_NORMAL_TELESCOPE_GRADED = prove
 (`!n S cval env phi r ctx fuel prog base j cur st ks nds body st' rho.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_framedTypeAt S cval env phi rho(base+j)cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) ==>
   source_gradedTy S cval env phi rho
    (source_mkPis(source_readFields(base+j)nds)(source_readAt(base+j+n)body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_GOOD_TELESCOPE_GRADED THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NORMAL_FIELDS_GOOD THEN ASM_MESON_TAC[];
    X_GEN_TAC `xs:V list` THEN DISCH_TAC THEN
    ASM_MESON_TAC[SOURCE_NORMAL_TELESCOPE_TAIL;SOURCE_FRAMED_TYPE_AT_GRADE]]);;
let source_normal_grading_theorems = [
 "SOURCE_GOOD_TELESCOPE_GRADED",SOURCE_GOOD_TELESCOPE_GRADED;
 "SOURCE_NORMAL_TELESCOPE_GRADED",SOURCE_NORMAL_TELESCOPE_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NORMAL GRADING VERIFIED] %s\n%!" name)source_normal_grading_theorems;;
