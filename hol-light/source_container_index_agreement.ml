(* Domain-by-domain equality of a dependent telescope across two frames.
   N2 supplies this equality from its executed raw no-hole guard, including
   all dependent binder shifts. No semantic Pi inversion is used. *)
open Con_leche;;
open Source_container_index_holes;;
open Source_hole_values;;
open Source_field_towers;;
let SOURCE_TELE_EQ = new_recursive_definition list_RECURSION
 `(!S cval env phi rho rho'. source_teleEq S cval env phi rho rho' [] <=> T) /\
  (!S cval env phi rho rho' A fs. source_teleEq S cval env phi rho rho'(CONS A fs) <=>
   interp S cval env A phi rho=interp S cval env A phi rho' /\
   (!x. source_teleEq S cval env phi(vpush x rho)(vpush x rho')fs))`;;
let SOURCE_TELE_EQ_NO_HOLES = prove
 (`!fs S cval env phi p rho rho'. source_teleNoHoles p fs /\ source_agreeOff p rho rho' ==>
   source_teleEq S cval env phi rho rho' fs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_TELE_NO_HOLES;SOURCE_TELE_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_NO_HOLES_READING];
    X_GEN_TAC `x:V` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `source_shiftHole p` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_AGREE_OFF_PUSH THEN ASM_REWRITE_TAC[]]);;
let SOURCE_TELE_EQ_SPINE = prove
 (`!fs S cval env phi rho rho'. source_teleEq S cval env phi rho rho' fs ==>
   !xs. source_spineFit S cval env phi rho fs xs <=> source_spineFit S cval env phi rho' fs xs`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_SPINE_FIT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TELE_EQ] THEN STRIP_TAC THEN X_GEN_TAC `xs:V list` THEN
  STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  ASM_REWRITE_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS] THEN ASM_MESON_TAC[]);;
let SOURCE_TELE_EQ_TOWER = prove
 (`!fs S cval env phi rho rho'. source_teleEq S cval env phi rho rho' fs ==>
   !w. source_fieldTower S cval env phi rho w fs=source_fieldTower S cval env phi rho' w fs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_TELE_EQ;SOURCE_FIELD_TOWER] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `w:num` THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN ABS_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_TELE_EQ_HOLE = prove
 (`!fs S cval env phi rho rho'. source_teleEq S cval env phi rho rho' fs ==>
   !g. source_holeFamily S cval env phi rho fs g=source_holeFamily S cval env phi rho' fs g`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_TELE_EQ;SOURCE_HOLE_FAMILY] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `g:V list->V` THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN ABS_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_NEST_INDEX_AGREEMENT = prove
 (`!ctx hi key ni ty d S cval env phi rho rho'.
   source_nestInstType ctx hi key=INR(ni,ty) /\ source_fvarRange ty<=d /\ source_bvarBound ty=0 /\
   source_agreeOff(source_closedHoles d(source_ctxNumParams ctx)hi)rho rho' ==>
   source_teleEq S cval env phi rho rho'(source_readCtorFields d ni ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_TELE_EQ_NO_HOLES THEN
  EXISTS_TAC `source_closedHoles d(source_ctxNumParams ctx)hi` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_NEST_INDEX_CLOSED_HOLES THEN EXISTS_TAC `key:source_nest_key` THEN ASM_REWRITE_TAC[]);;
let source_container_index_agreement_theorems=[
 "SOURCE_TELE_EQ_NO_HOLES",SOURCE_TELE_EQ_NO_HOLES;
 "SOURCE_TELE_EQ_SPINE",SOURCE_TELE_EQ_SPINE;
 "SOURCE_TELE_EQ_TOWER",SOURCE_TELE_EQ_TOWER;
 "SOURCE_TELE_EQ_HOLE",SOURCE_TELE_EQ_HOLE;
 "SOURCE_NEST_INDEX_AGREEMENT",SOURCE_NEST_INDEX_AGREEMENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER INDEX AGREEMENT VERIFIED] %s\n%!" name)source_container_index_agreement_theorems;;
