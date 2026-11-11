(* Curried semantic hole values. Application follows the actual dependent
   field telescope, and membership retains the typed codomain condition. *)
open Con_leche;;
open Source_block_shape;;
open Source_hole_spines;;
let SOURCE_HOLE_FAMILY = new_recursive_definition list_RECURSION
 `(!S cval env phi rho g. source_holeFamily S cval env phi rho [] g=g []) /\
  (!S cval env phi rho A fs g. source_holeFamily S cval env phi rho(CONS A fs)g=
   st_lamV S(interp S cval env A phi rho)(\x. source_holeFamily S cval env phi(vpush x rho)fs(\xs. g(CONS x xs))))`;;
let SOURCE_PI_FIELDS = new_recursive_definition list_RECURSION
 `(!S cval env phi rho leaf. source_piFields S cval env phi rho [] leaf=leaf rho) /\
  (!S cval env phi rho A fs leaf. source_piFields S cval env phi rho(CONS A fs)leaf=
   st_piV S(interp S cval env A phi rho)(\x. source_piFields S cval env phi(vpush x rho)fs leaf))`;;
let SOURCE_HOLE_FAMILY_APP = prove
 (`!fs S cval env phi rho xs g. SetTheory S /\ source_spineFit S cval env phi rho fs xs ==>
   spine_apps S(source_holeFamily S cval env phi rho fs g)xs=g xs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_SPINE_FIT] THEN SIMP_TAC[SOURCE_HOLE_FAMILY;spine_apps];
    REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[SOURCE_HOLE_FAMILY;spine_apps;ST_APP_LAMV_ALL]]);;
let SOURCE_PI_FIELDS_TYPED = prove
 (`!fs S cval env phi rho leaf. SetTheory S /\
   (!xs. source_spineFit S cval env phi rho fs xs ==> st_IsTy S(leaf(source_consValues xs rho))) ==>
   st_IsTy S(source_piFields S cval env phi rho fs leaf)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_PI_FIELDS] THENL
   [MESON_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_CONS_VALUES];
    MESON_TAC[ST_ISTY_PIV]]);;
let SOURCE_HOLE_FAMILY_MEMBER = prove
 (`!fs S cval env phi rho leaf g. SetTheory S /\
   (!xs. source_spineFit S cval env phi rho fs xs ==> st_mem S(g xs)(leaf(source_consValues xs rho))) /\
   (!xs. source_spineFit S cval env phi rho fs xs ==> st_IsTy S(leaf(source_consValues xs rho))) ==>
   st_mem S(source_holeFamily S cval env phi rho fs g)(source_piFields S cval env phi rho fs leaf)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_HOLE_FAMILY;SOURCE_PI_FIELDS] THEN MESON_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_CONS_VALUES];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_HOLE_FAMILY;SOURCE_PI_FIELDS] THEN
    MATCH_MP_TAC ST_LAMV_MEM THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `x:V` THEN DISCH_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_SPINE_FIT_CONS;SOURCE_CONS_VALUES];
      MATCH_MP_TAC SOURCE_PI_FIELDS_TYPED THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_SPINE_FIT_CONS;SOURCE_CONS_VALUES]]]);;
let SOURCE_PI_FIELDS_READING = prove
 (`!fs S cval env phi rho body. source_piFields S cval env phi rho fs(\r. interp S cval env body phi r)=
   interp S cval env(source_mkPis fs body)phi rho`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_PI_FIELDS;SOURCE_MK_PIS;interp]);;
let SOURCE_HOLE_FAMILY_TYPE_MEMBER = prove
 (`!fs S cval env phi rho body g. SetTheory S /\ GradedDenoted S cval env(source_mkPis fs body)phi rho /\
   (!xs. source_spineFit S cval env phi rho fs xs ==> st_mem S(g xs)(interp S cval env body phi(source_consValues xs rho))) ==>
   st_mem S(source_holeFamily S cval env phi rho fs g)(interp S cval env(source_mkPis fs body)phi rho)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_MK_PIS;SOURCE_HOLE_FAMILY] THEN MESON_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_CONS_VALUES];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MK_PIS;GradedDenoted;SOURCE_HOLE_FAMILY;interp] THEN STRIP_TAC THEN
    MATCH_MP_TAC ST_LAMV_MEM THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_SPINE_FIT_CONS;SOURCE_CONS_VALUES]]);;
let source_hole_values_theorems = [
 "SOURCE_HOLE_FAMILY_APP",SOURCE_HOLE_FAMILY_APP;
 "SOURCE_PI_FIELDS_TYPED",SOURCE_PI_FIELDS_TYPED;
 "SOURCE_HOLE_FAMILY_MEMBER",SOURCE_HOLE_FAMILY_MEMBER;
 "SOURCE_PI_FIELDS_READING",SOURCE_PI_FIELDS_READING;
 "SOURCE_HOLE_FAMILY_TYPE_MEMBER",SOURCE_HOLE_FAMILY_TYPE_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HOLE VALUES VERIFIED] %s\n%!" name)source_hole_values_theorems;;
