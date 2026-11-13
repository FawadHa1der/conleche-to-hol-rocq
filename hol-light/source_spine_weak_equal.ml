(* Weak source comparisons become ordinary equality on the same graded
   dependent telescope, including its proof-valued domains. *)
open Con_leche;;
open Source_comparison_values;;
open Source_normal_fields;;
let SOURCE_WEAK_SAME_TYPE_EQ = prove
 (`!S A x y. SetTheory S /\ st_IsTy S A /\ st_mem S x A /\ st_mem S y A /\
   source_weakEq S x y ==> x=y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[st_IsTy;st_Strict1;SOURCE_WEAK_EQ] THEN
  MESON_TAC[ST_MEM_UNIV_ZERO]);;
let SOURCE_GOOD_SPINE_WEAK_EQUAL = prove
 (`!fs S cval env phi rho xs ys. SetTheory S /\ source_goodFields S cval env phi rho fs /\
   source_spineFit S cval env phi rho fs xs /\ source_spineFit S cval env phi rho fs ys /\
   ALL2(source_weakEq S)xs ys ==> xs=ys`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_SPINE_FIT] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  STRUCT_CASES_TAC(ISPEC `ys:V list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;SOURCE_GOOD_FIELDS;ALL2] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `a0:V=a0'` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC SOURCE_WEAK_SAME_TYPE_EQ THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`interp S cval env h phi rho`] THEN ASM_MESON_TAC[SOURCE_GRADEDTY];
    ASM_REWRITE_TAC[CONS_11] THEN ASM_MESON_TAC[]]);;
let source_spine_weak_equal_theorems=[
 "SOURCE_WEAK_SAME_TYPE_EQ",SOURCE_WEAK_SAME_TYPE_EQ;
 "SOURCE_GOOD_SPINE_WEAK_EQUAL",SOURCE_GOOD_SPINE_WEAK_EQUAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SPINE WEAK EQUAL VERIFIED] %s\n%!" name)source_spine_weak_equal_theorems;;
