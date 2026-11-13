(* Graded application witnesses recover the dependent index domains of a
   concrete former. This derives fitting indices from the checked reading,
   rather than imposing a further source-side check. *)
open Con_leche;;
open Spine_model;;
open Source_hole_values;;
let SOURCE_SLOTS_TELESCOPE_FIT = prove
 (`!fs S cval env phi rho xs f leaf.
   SetTheory S /\ LENGTH xs=LENGTH fs /\ spine_slots S f xs /\
   ~(spine_apps S f xs=st_pt S) /\
   st_mem S f(source_piFields S cval env phi rho fs leaf) ==>
   source_spineFit S cval env phi rho fs xs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH;LENGTH_EQ_NIL;SOURCE_SPINE_FIT] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  REWRITE_TAC[LENGTH;NOT_SUC;SUC_INJ;SOURCE_PI_FIELDS;SOURCE_SPINE_FIT_CONS] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`f:V`;`a0:V`;`a1:V list`;`interp S cval env h phi rho`;
    `\x. source_piFields S cval env phi(vpush x rho)t leaf`]SPINE_SLOTS_TYPED_CONS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC[`st_app S f a0`;`leaf:(num->V)->V`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_GRADED_TELESCOPE_FIT = prove
 (`!S cval env phi rho args f params fs body.
   SetTheory S /\ LENGTH args=LENGTH fs /\
   GradedDenoted S cval env(mkAppN f args)phi rho /\
   ~(interp S cval env(mkAppN f args)phi rho=st_pt S) /\
   st_mem S(interp S cval env f phi rho)(interp S cval env(source_mkPis fs body)phi params) ==>
   source_spineFit S cval env phi params fs(MAP(\a. interp S cval env a phi rho)args)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_SLOTS_TELESCOPE_FIT THEN
  MAP_EVERY EXISTS_TAC[`interp S cval env f phi rho`;`\r. interp S cval env body phi r`] THEN
  ASM_REWRITE_TAC[LENGTH_MAP;SOURCE_PI_FIELDS_READING;GSYM SPINE_INTERP_APPS] THEN
  ASM_MESON_TAC[GRADED_SPINE_INV]);;
let SOURCE_TYPE_RETURN_INDICES_FIT = prove
 (`!S cval env phi rho body params fs ty.
   SetTheory S /\ LENGTH(getAppArgs body)=LENGTH fs /\
   GradedDenoted S cval env body phi rho /\ st_IsTy S(interp S cval env body phi rho) /\
   st_mem S(interp S cval env(getAppFn body)phi rho)(interp S cval env(source_mkPis fs ty)phi params) ==>
   source_spineFit S cval env phi params fs(MAP(\a. interp S cval env a phi rho)(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_GRADED_TELESCOPE_FIT THEN
  MAP_EVERY EXISTS_TAC[`getAppFn body`;`ty:kexpr`] THEN
  ASM_REWRITE_TAC[MKAPPN_GETAPP] THEN ASM_MESON_TAC[ST_ISTY_NE_PT]);;
let source_typed_index_spine_theorems=[
 "SOURCE_SLOTS_TELESCOPE_FIT",SOURCE_SLOTS_TELESCOPE_FIT;
 "SOURCE_GRADED_TELESCOPE_FIT",SOURCE_GRADED_TELESCOPE_FIT;
 "SOURCE_TYPE_RETURN_INDICES_FIT",SOURCE_TYPE_RETURN_INDICES_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE TYPED INDEX SPINE VERIFIED] %s\n%!" name)source_typed_index_spine_theorems;;
