(* Total full-length hole application, including the primitive empty/point
   results outside a telescope domain. No fitting-spine premise is added. *)
open Con_leche;;
open Spine_model;;
open Source_hole_application;;
let SOURCE_HOLE_FULL = prove
 (`!fs S cval env phi rho xs g. SetTheory S /\ LENGTH xs=LENGTH fs ==>
   (source_spineFit S cval env phi rho fs xs /\
    spine_apps S(source_holeFamily S cval env phi rho fs g)xs=g xs) \/
   (~source_spineFit S cval env phi rho fs xs /\
    (spine_apps S(source_holeFamily S cval env phi rho fs g)xs=st_empty S \/
     spine_apps S(source_holeFamily S cval env phi rho fs g)xs=st_pt S))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH;LENGTH_EQ_NIL] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_HOLE_FAMILY;SOURCE_SPINE_FIT;spine_apps];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  REWRITE_TAC[LENGTH;NOT_SUC;SUC_INJ;SOURCE_SPINE_FIT_CONS] THEN STRIP_TAC THEN
  ASM_CASES_TAC `st_mem S a0(interp S cval env h phi rho)` THENL
   [ASM_SIMP_TAC[SOURCE_HOLE_FAMILY;spine_apps;ST_APP_LAMV_ALL] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `vpush a0 rho`;`a1:V list`;`\ys. (g:V list->V)(CONS a0 ys)`]) THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[SOURCE_HOLE_FAMILY;spine_apps;SOURCE_LAMV_OFF] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[SOURCE_APPS_EMPTY;SPINE_APPS_PT]]);;
let SOURCE_HOLE_TYPED_FULL = prove
 (`!S cval env phi rho fs xs g. SetTheory S /\ LENGTH xs=LENGTH fs /\
   st_IsTy S(spine_apps S(source_holeFamily S cval env phi rho fs g)xs) ==>
   (source_spineFit S cval env phi rho fs xs /\
    spine_apps S(source_holeFamily S cval env phi rho fs g)xs=g xs) \/
   spine_apps S(source_holeFamily S cval env phi rho fs g)xs=st_empty S`,
  MESON_TAC[SOURCE_HOLE_FULL;ST_ISTY_NE_PT]);;
let source_hole_total_theorems = [
 "SOURCE_HOLE_FULL",SOURCE_HOLE_FULL;
 "SOURCE_HOLE_TYPED_FULL",SOURCE_HOLE_TYPED_FULL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HOLE TOTAL VERIFIED] %s\n%!" name)source_hole_total_theorems;;
