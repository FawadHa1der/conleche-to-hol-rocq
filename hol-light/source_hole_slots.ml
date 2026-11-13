(* Full graded application of the concrete curried value recovers every
   original dependent domain. No codomain or external typing oracle is used. *)
open Con_leche;;
open Source_hole_values;;
open Source_lam_slots;;
let SOURCE_HOLE_SLOTS_FIT = prove
 (`!fs S cval env phi rho xs g. SetTheory S /\ LENGTH xs=LENGTH fs /\
   spine_slots S(source_holeFamily S cval env phi rho fs g)xs /\
   ~(spine_apps S(source_holeFamily S cval env phi rho fs g)xs=st_pt S) ==>
   source_spineFit S cval env phi rho fs xs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH;LENGTH_EQ_NIL;SOURCE_SPINE_FIT] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  REWRITE_TAC[LENGTH;NOT_SUC;SUC_INJ;SOURCE_HOLE_FAMILY;SOURCE_SPINE_FIT_CONS] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`interp S cval env h phi rho`;
    `\x. source_holeFamily S cval env phi(vpush x rho)t(\ys. g(CONS x ys))`;`a0:V`;`a1:V list`]
    SOURCE_LAMV_SLOTS_CONS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `\ys:V list. (g:V list->V)(CONS a0 ys)` THEN ASM_REWRITE_TAC[]);;
let SOURCE_HOLE_SLOTS_APP = prove
 (`!S cval env phi rho fs xs g. SetTheory S /\ LENGTH xs=LENGTH fs /\
   spine_slots S(source_holeFamily S cval env phi rho fs g)xs /\
   ~(spine_apps S(source_holeFamily S cval env phi rho fs g)xs=st_pt S) ==>
   source_spineFit S cval env phi rho fs xs /\
   spine_apps S(source_holeFamily S cval env phi rho fs g)xs=g xs`,
  MESON_TAC[SOURCE_HOLE_SLOTS_FIT;SOURCE_HOLE_FAMILY_APP]);;
let SOURCE_HOLE_PREFIX_SLOTS = prove
 (`!S cval env phi rho fs xs ys g. SetTheory S /\ LENGTH xs=LENGTH fs /\
   spine_slots S(source_holeFamily S cval env phi rho fs g)(APPEND xs ys) /\
   ~(spine_apps S(source_holeFamily S cval env phi rho fs g)(APPEND xs ys)=st_pt S) ==>
   source_spineFit S cval env phi rho fs xs /\
   spine_apps S(source_holeFamily S cval env phi rho fs g)xs=g xs /\
   spine_slots S(g xs)ys /\ ~(spine_apps S(g xs)ys=st_pt S)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SPINE_SLOTS_APPEND;SPINE_APPS_APPEND] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(spine_apps S(source_holeFamily S cval env phi rho fs g)xs=st_pt S)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SPINE_APPS_NE_PT];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env phi rho fs xs /\
    spine_apps S(source_holeFamily S cval env phi rho fs g)xs=g xs` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_HOLE_SLOTS_APP THEN ASM_REWRITE_TAC[];ASM_MESON_TAC[]]);;
let source_hole_slots_theorems=[
 "SOURCE_HOLE_SLOTS_FIT",SOURCE_HOLE_SLOTS_FIT;
 "SOURCE_HOLE_SLOTS_APP",SOURCE_HOLE_SLOTS_APP;
 "SOURCE_HOLE_PREFIX_SLOTS",SOURCE_HOLE_PREFIX_SLOTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HOLE SLOTS VERIFIED] %s\n%!" name)source_hole_slots_theorems;;
