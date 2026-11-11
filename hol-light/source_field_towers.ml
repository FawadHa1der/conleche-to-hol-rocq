(* The actual dependent field carrier, using primitive sigma sets and the
   uniform unit terminator. Prop carriers squash values while retaining the
   existence of an entire fitting dependent field list. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_types;;
open Set_model_ops;;
open Set_theory_sigma;;
open Source_hole_spines;;
open Source_tuple_values;;
let SOURCE_SIGMA_MEMBERS = prove
 (`!S w A B z. SetTheory S ==>
   (st_mem S z(c_sigmaSet(st_core S)w A B) <=>
    ?x y. st_mem S x A /\ st_mem S y(B x) /\
      z=if w=0 then st_pt S else st_opair S x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SET_THEORY;st_mem;st_pt;ST_OPAIR_CORE;c_sigmaSet] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[C_MEM_TRUTHVAL;C_MEM_SIGMA_PAIRS] THEN MESON_TAC[]);;
let SOURCE_UNIT_MEMBERS = prove
 (`!S w z. SetTheory S ==>
   (st_mem S z(c_unitSetAt(st_core S)w) <=> z=source_tupW S w [])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[st_mem;C_MEM_UNITSETAT;GSYM SET_THEORY;c_unitAt;SOURCE_TUP_W;SOURCE_MK_TOWER;
    ST_EMPTY_CORE;st_pt]);;
let SOURCE_SIGMA_TYPED = prove
 (`!S w A B. SetTheory S /\ st_mem S A(st_tg S w) /\
   (!x. st_mem S x A ==> st_mem S(B x)(st_typeU S w)) ==>
   st_mem S(c_sigmaSet(st_core S)w A B)(st_typeU S w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SET_THEORY;st_mem;st_tg;st_typeU;st_univ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`st_core S:V set_core`;`w:num`;`w:num`;`A:V`;`B:V->V`] C_SIGMA_MEM_TYU_TG) THEN
  REWRITE_TAC[MAX;LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[C_MEM_TYU]);;
let SOURCE_FIELD_TOWER = new_recursive_definition list_RECURSION
 `(!S cval env phi rho w. source_fieldTower S cval env phi rho w []=c_unitSetAt(st_core S)w) /\
  (!S cval env phi rho w A fs. source_fieldTower S cval env phi rho w(CONS A fs)=
   c_sigmaSet(st_core S)w(interp S cval env A phi rho)
    (\x. source_fieldTower S cval env phi(vpush x rho)w fs))`;;
let SOURCE_FIELD_BOUNDS = new_recursive_definition list_RECURSION
 `(!S cval env phi rho w. source_fieldBounds S cval env phi rho w [] <=> T) /\
  (!S cval env phi rho w A fs. source_fieldBounds S cval env phi rho w(CONS A fs) <=>
   st_mem S(interp S cval env A phi rho)(st_tg S w) /\
   !x. st_mem S x(interp S cval env A phi rho) ==> source_fieldBounds S cval env phi(vpush x rho)w fs)`;;
let SOURCE_SPINE_FIT_SHAPE = prove
 (`!S cval env phi rho A fs vs. source_spineFit S cval env phi rho(CONS A fs)vs <=>
   ?x xs. vs=CONS x xs /\ st_mem S x(interp S cval env A phi rho) /\
    source_spineFit S cval env phi(vpush x rho)fs xs`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `vs:V list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;distinctness "list";CONS_11] THEN MESON_TAC[]);;
let SOURCE_FIELD_TOWER_MEMBERS = prove
 (`!fs S cval env phi rho w z. SetTheory S ==>
   (st_mem S z(source_fieldTower S cval env phi rho w fs) <=>
    ?xs. source_spineFit S cval env phi rho fs xs /\ z=source_tupW S w xs)`,
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[SOURCE_FIELD_TOWER;SOURCE_UNIT_MEMBERS;SOURCE_SPINE_FIT] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[SOURCE_FIELD_TOWER;SOURCE_SIGMA_MEMBERS] THEN
    REWRITE_TAC[SOURCE_SPINE_FIT_SHAPE;UNWIND_THM2] THEN ASM_CASES_TAC `w=0` THEN
    ASM_REWRITE_TAC[SOURCE_TUP_W;SOURCE_MK_TOWER] THEN MESON_TAC[SOURCE_MK_TOWER]]);;
let SOURCE_FIELD_TOWER_TYPED = prove
 (`!fs S cval env phi rho w. SetTheory S /\ source_fieldBounds S cval env phi rho w fs ==>
   st_mem S(source_fieldTower S cval env phi rho w fs)(st_typeU S w)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_FIELD_TOWER;st_mem;st_typeU;st_univ;SET_THEORY] THEN MESON_TAC[C_UNITSETAT_MEM_TYU];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FIELD_BOUNDS;SOURCE_FIELD_TOWER] THEN STRIP_TAC THEN
    MATCH_MP_TAC SOURCE_SIGMA_TYPED THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let SOURCE_FIELD_TOWER_MONO = prove
 (`!S cval env phi r fs w. SetTheory S /\ source_teleMono S cval env phi r fs ==>
   !rho rho'. r rho rho' ==>
    source_subsetV S(source_fieldTower S cval env phi rho w fs)(source_fieldTower S cval env phi rho' w fs)`,
  REWRITE_TAC[SOURCE_SUBSET_V] THEN MESON_TAC[SOURCE_FIELD_TOWER_MEMBERS;SOURCE_SPINE_FIT_MONO]);;
let source_field_towers_theorems = [
 "SOURCE_SIGMA_MEMBERS",SOURCE_SIGMA_MEMBERS;
 "SOURCE_UNIT_MEMBERS",SOURCE_UNIT_MEMBERS;
 "SOURCE_SIGMA_TYPED",SOURCE_SIGMA_TYPED;
 "SOURCE_SPINE_FIT_SHAPE",SOURCE_SPINE_FIT_SHAPE;
 "SOURCE_FIELD_TOWER_MEMBERS",SOURCE_FIELD_TOWER_MEMBERS;
 "SOURCE_FIELD_TOWER_TYPED",SOURCE_FIELD_TOWER_TYPED;
 "SOURCE_FIELD_TOWER_MONO",SOURCE_FIELD_TOWER_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FIELD TOWERS VERIFIED] %s\n%!" name)source_field_towers_theorems;;
