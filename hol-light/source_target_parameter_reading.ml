(* Both transformations executed before recursive-class parameter
   comparison preserve the original parameter reading in the concrete
   frame of full named former values. *)
open Con_leche;;
open Source_target_full_formers;;
open Source_target_canon_reading;;
let SOURCE_TARGET_PARAMETER_READING = prove
 (`!e names us tys pfvs S cval env phi rho.
   LENGTH tys=LENGTH names /\ source_boundVariables pfvs /\
   source_fvarRange e<=LENGTH pfvs /\ source_bvarBound e=0 ==>
   interp S cval env(source_readAt(LENGTH pfvs+LENGTH tys)
    (source_targetAbs names us(source_targetHoles tys(LENGTH pfvs))(source_targetCanonParams pfvs e)))phi
     (source_consValues(source_targetFormerValues S cval env phi us names)rho)=
   interp S cval env(source_readAt(LENGTH pfvs)e)phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_targetCanonParams pfvs e`;`names:kname list`;`us:klevel list`;
    `source_targetHoles tys(LENGTH(pfvs:kexpr list))`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`source_consValues(source_targetFormerValues S cval env phi us names)rho`;
    `LENGTH(pfvs:kexpr list)+LENGTH(tys:kexpr list)`]SOURCE_TARGET_ABS_READ_AT) THEN
  ANTS_TAC THENL [MATCH_MP_TAC SOURCE_TARGET_FULL_FORMER_IMAGES THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_TARGET_CANON_READ_AT] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL[`LENGTH(pfvs:kexpr list)`;`e:kexpr`;`source_targetFormerValues S cval env phi us names`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_BOUNDS_LIFT_READ) THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_FORMER_VALUES;LENGTH_MAP]);;
let source_target_parameter_reading_theorems=["SOURCE_TARGET_PARAMETER_READING",SOURCE_TARGET_PARAMETER_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TARGET PARAMETER READING VERIFIED] %s\n%!" name)source_target_parameter_reading_theorems;;
