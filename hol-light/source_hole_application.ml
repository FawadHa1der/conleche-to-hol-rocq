(* Full-length applications of curried holes, including arguments outside
   their dependent domains. Point collapse and empty graph application are
   derived from the primitive operations, as in upstream HoleFrame. *)
open Con_leche;;
open Source_hole_spines;;
open Source_hole_values;;
open Source_off_domain;;
let SOURCE_HOLE_POINT_IFF = prove
 (`!fs S cval env phi rho g g'. SetTheory S /\
   (!xs. source_spineFit S cval env phi rho fs xs ==> ~(g xs=st_pt S)) /\
   (!xs. source_spineFit S cval env phi rho fs xs ==> ~(g' xs=st_pt S)) ==>
   (source_holeFamily S cval env phi rho fs g=st_pt S <=>
    source_holeFamily S cval env phi rho fs g'=st_pt S)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_HOLE_FAMILY] THEN MESON_TAC[SOURCE_SPINE_FIT_NIL];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_HOLE_FAMILY] THEN
    ASM_SIMP_TAC[SOURCE_LAMV_POINT_IFF] THEN
    SUBGOAL_THEN `!x. st_mem S x(interp S cval env h phi rho) ==>
      (source_holeFamily S cval env phi(vpush x rho)t(\xs. g(CONS x xs))=st_pt S <=>
       source_holeFamily S cval env phi(vpush x rho)t(\xs. g'(CONS x xs))=st_pt S)` ASSUME_TAC THENL
     [X_GEN_TAC `x:V` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_SPINE_FIT_CONS];ASM_MESON_TAC[]]]);;
let SOURCE_HOLE_NOFIT = prove
 (`!fs S cval env phi rho xs g g'. SetTheory S /\
   (!ys. source_spineFit S cval env phi rho fs ys ==> ~(g ys=st_pt S)) /\
   (!ys. source_spineFit S cval env phi rho fs ys ==> ~(g' ys=st_pt S)) /\
   LENGTH xs=LENGTH fs /\ ~source_spineFit S cval env phi rho fs xs ==>
   spine_apps S(source_holeFamily S cval env phi rho fs g)xs=
   spine_apps S(source_holeFamily S cval env phi rho fs g')xs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH;LENGTH_EQ_NIL;SOURCE_SPINE_FIT] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
    REWRITE_TAC[LENGTH;NOT_SUC;SUC_INJ;SOURCE_SPINE_FIT_CONS] THEN STRIP_TAC THEN
    ASM_CASES_TAC `st_mem S a0(interp S cval env h phi rho)` THENL
     [ASM_SIMP_TAC[SOURCE_HOLE_FAMILY;spine_apps;ST_APP_LAMV_ALL] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[SOURCE_SPINE_FIT_CONS];
      SUBGOAL_THEN
       `(source_holeFamily S cval env phi rho(CONS h t)g=st_pt S <=>
         source_holeFamily S cval env phi rho(CONS h t)g'=st_pt S)` ASSUME_TAC THENL
       [MATCH_MP_TAC SOURCE_HOLE_POINT_IFF THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[SOURCE_SPINE_FIT_CONS];
        RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_HOLE_FAMILY]) THEN
        ASM_SIMP_TAC[SOURCE_HOLE_FAMILY;spine_apps;SOURCE_LAMV_OFF]]]]);;
let source_hole_application_theorems = [
 "SOURCE_HOLE_POINT_IFF",SOURCE_HOLE_POINT_IFF;
 "SOURCE_HOLE_NOFIT",SOURCE_HOLE_NOFIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HOLE APPLICATION VERIFIED] %s\n%!" name)source_hole_application_theorems;;
