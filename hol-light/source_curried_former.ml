(* Concrete member formers, curried over both the parameter telescope and
   the index telescope, with values in the primitive least fixed point. *)
open Con_leche;;
open Set_theory_family;;
open Set_theory_tuple;;
open Source_accepted_lfp;;
open Source_member_satisfaction;;
open Source_hole_values;;
let SOURCE_CANDIDATE_FORMER_MEMBER = prove
 (`!S cval env phi rho w k ids iws X m s.
   SetTheory S /\ m<k /\ Level_eval phi s=w /\
   c_inTupleSpace(st_core S)w k(\j. source_fieldTower S cval env phi rho(iws j)(ids j))X ==>
   st_mem S(source_holeFamily S cval env phi rho(ids m)(\ys. st_app S(X m)(source_tupW S(iws m)ys)))
    (interp S cval env(source_mkPis((ids:num->kexpr list)m)(ESort s))phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM SOURCE_PI_FIELDS_READING] THEN
  MATCH_MP_TAC SOURCE_HOLE_FAMILY_MEMBER THEN ASM_SIMP_TAC[interp;ST_ISTY_TYPEU] THEN
  X_GEN_TAC `xs:V list` THEN DISCH_TAC THEN REWRITE_TAC[st_mem;st_typeU;st_univ;st_app] THEN
  MATCH_MP_TAC C_FAMSPACE_APP_TYU THEN EXISTS_TAC `source_fieldTower S cval env phi rho((iws:num->num)m)((ids:num->kexpr list)m)` THEN
  ASM_REWRITE_TAC[GSYM SET_THEORY] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[c_inTupleSpace];
    REWRITE_TAC[GSYM st_mem] THEN ASM_SIMP_TAC[SOURCE_FIELD_TOWER_MEMBERS] THEN
    EXISTS_TAC `xs:V list` THEN ASM_REWRITE_TAC[]]);;
let SOURCE_ACCEPTED_FORMER_AT = new_definition
 `source_acceptedFormerAt S cval env phi ctx base values iws fields results m=
   source_holeFamily S cval env phi(source_consValues values base)(source_contextIndices ctx m)
    (\ys. st_app S(source_acceptedCarrier S cval env phi ctx base values iws fields results m)(source_tupW S(iws m)ys))`;;
let SOURCE_CURRIED_FORMER = new_definition
 `source_curriedFormer S cval env phi ctx base pds iws fields results m=
   source_holeFamily S cval env phi base pds
    (\values. source_acceptedFormerAt S cval env phi ctx base values iws fields results m)`;;
let SOURCE_ACCEPTED_FORMER_AT_MEMBER = prove
 (`!S cval env phi ctx base values iws fields results m.
   SetTheory S /\ m<LENGTH(source_ctxNames ctx) ==>
   st_mem S(source_acceptedFormerAt S cval env phi ctx base values iws fields results m)
    (interp S cval env(source_mkPis(source_contextIndices ctx m)(ESort(source_ctxSort ctx)))phi(source_consValues values base))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_ACCEPTED_FORMER_AT] THEN
  MATCH_MP_TAC SOURCE_CANDIDATE_FORMER_MEMBER THEN
  MAP_EVERY EXISTS_TAC[`Level_eval phi(source_ctxSort ctx)`;`LENGTH(source_ctxNames ctx)`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
   `base:num->V`;`values:V list`;`iws:num->num`;`fields:num->(kexpr list)list`;`results:num->(kexpr list)list`]
   SOURCE_ACCEPTED_CARRIER_TYPED) THEN ASM_REWRITE_TAC[SOURCE_ACCEPTED_INDEX_SPACE]);;
let SOURCE_CURRIED_FORMER_APP = prove
 (`!S cval env phi ctx base pds iws fields results m values.
   SetTheory S /\ source_spineFit S cval env phi base pds values ==>
   spine_apps S(source_curriedFormer S cval env phi ctx base pds iws fields results m)values=
    source_acceptedFormerAt S cval env phi ctx base values iws fields results m`,
  REWRITE_TAC[SOURCE_CURRIED_FORMER] THEN SIMP_TAC[SOURCE_HOLE_FAMILY_APP]);;
let SOURCE_CURRIED_FORMER_MEMBER = prove
 (`!S cval env phi ctx base pds iws fields results m.
   SetTheory S /\ m<LENGTH(source_ctxNames ctx) ==>
   st_mem S(source_curriedFormer S cval env phi ctx base pds iws fields results m)
    (interp S cval env(source_mkPis pds(source_mkPis(source_contextIndices ctx m)(ESort(source_ctxSort ctx))))phi base)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CURRIED_FORMER] THEN
  GEN_REWRITE_TAC RAND_CONV[GSYM SOURCE_PI_FIELDS_READING] THEN
  MATCH_MP_TAC SOURCE_HOLE_FAMILY_MEMBER THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMER_AT_MEMBER];
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SOURCE_PI_FIELDS_READING] THEN
    MATCH_MP_TAC SOURCE_PI_FIELDS_TYPED THEN ASM_SIMP_TAC[interp;ST_ISTY_TYPEU]]);;
let SOURCE_MK_PIS_SORT_CONGR = prove
 (`!ds S cval env phi rho u v. Level_eval phi u=Level_eval phi v ==>
   interp S cval env(source_mkPis ds(ESort u))phi rho=interp S cval env(source_mkPis ds(ESort v))phi rho`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[SOURCE_MK_PIS;interp] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
let source_curried_former_theorems = [
 "SOURCE_CANDIDATE_FORMER_MEMBER",SOURCE_CANDIDATE_FORMER_MEMBER;
 "SOURCE_ACCEPTED_FORMER_AT_MEMBER",SOURCE_ACCEPTED_FORMER_AT_MEMBER;
 "SOURCE_CURRIED_FORMER_APP",SOURCE_CURRIED_FORMER_APP;
 "SOURCE_CURRIED_FORMER_MEMBER",SOURCE_CURRIED_FORMER_MEMBER;
 "SOURCE_MK_PIS_SORT_CONGR",SOURCE_MK_PIS_SORT_CONGR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CURRIED FORMER VERIFIED] %s\n%!" name)source_curried_former_theorems;;
