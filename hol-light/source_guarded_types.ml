(* Universe membership for the constructed field carriers. The zero-level
   carrier needs no positive-universe field bound; the source Prop squash is
   derived directly from the primitive truth-value construction. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_universe;;
open Set_theory_types;;
open Set_model_ops;;
open Set_theory_sigma;;
open Source_field_towers;;
open Source_guarded_towers;;
let SOURCE_TRUTH_BOUND = prove
 (`!S w p. SetTheory S ==> st_mem S(st_truthVal S p)(st_tg S w)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[ST_TRUTHVAL_CORE;st_mem;st_tg] THEN
  MP_TAC(ISPEC `st_core S:V set_core` C_TG_MONO) THEN ASM_REWRITE_TAC[GSYM SET_THEORY] THEN
  DISCH_THEN(MP_TAC o SPECL[`w:num`;`0`;`c_truthVal(st_core S)p`]) THEN
  ASM_SIMP_TAC[LE_0;c_tg;C_TRUTHVAL_IN_PROP;GSYM SET_THEORY]);;
let SOURCE_UNIT_TYPED = prove
 (`!S w. SetTheory S ==> st_mem S(c_unitSetAt(st_core S)w)(st_typeU S w)`,
  REWRITE_TAC[SET_THEORY;st_mem;st_typeU;st_univ] THEN MESON_TAC[C_UNITSETAT_MEM_TYU]);;
let SOURCE_GUARDED_TOWER_ZERO = prove
 (`!S cval env phi rho fs q. SetTheory S ==>
   st_mem S(source_guardedTower S cval env phi rho 0 fs q)(st_typeU S 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRUCT_CASES_TAC(ISPEC `fs:kexpr list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_GUARDED_TOWER;c_sigmaSet;st_mem;st_typeU;st_univ;C_TYU_ZERO] THEN
  MATCH_MP_TAC C_TRUTHVAL_IN_PROP THEN ASM_REWRITE_TAC[GSYM SET_THEORY]);;
let SOURCE_GUARDED_TOWER_TYPED = prove
 (`!fs S cval env phi rho w q. SetTheory S /\ source_fieldBounds S cval env phi rho w fs ==>
   st_mem S(source_guardedTower S cval env phi rho w fs q)(st_typeU S w)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_GUARDED_TOWER] THEN
    MATCH_MP_TAC SOURCE_SIGMA_TYPED THEN ASM_SIMP_TAC[SOURCE_TRUTH_BOUND;SOURCE_UNIT_TYPED];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FIELD_BOUNDS;SOURCE_GUARDED_TOWER] THEN STRIP_TAC THEN
    MATCH_MP_TAC SOURCE_SIGMA_TYPED THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let SOURCE_GUARDED_TOWER_LEVEL = prove
 (`!S cval env phi rho w fs q. SetTheory S /\
   (~(w=0) ==> source_fieldBounds S cval env phi rho w fs) ==>
   st_mem S(source_guardedTower S cval env phi rho w fs q)(st_typeU S w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `w=0` THENL
   [ASM_SIMP_TAC[SOURCE_GUARDED_TOWER_ZERO];ASM_MESON_TAC[SOURCE_GUARDED_TOWER_TYPED]]);;
let SOURCE_CTOR_FIBRE_TYPED = prove
 (`!S cval env phi w iw rho fs es idx. SetTheory S /\
   (~(w=0) ==> source_fieldBounds S cval env phi rho w fs) ==>
   st_mem S(source_ctorFibre S cval env phi w iw rho fs es idx)(st_typeU S w)`,
  REWRITE_TAC[SOURCE_CTOR_FIBRE] THEN MESON_TAC[SOURCE_GUARDED_TOWER_LEVEL]);;
let source_guarded_types_theorems = [
 "SOURCE_TRUTH_BOUND",SOURCE_TRUTH_BOUND;
 "SOURCE_UNIT_TYPED",SOURCE_UNIT_TYPED;
 "SOURCE_GUARDED_TOWER_ZERO",SOURCE_GUARDED_TOWER_ZERO;
 "SOURCE_GUARDED_TOWER_TYPED",SOURCE_GUARDED_TOWER_TYPED;
 "SOURCE_GUARDED_TOWER_LEVEL",SOURCE_GUARDED_TOWER_LEVEL;
 "SOURCE_CTOR_FIBRE_TYPED",SOURCE_CTOR_FIBRE_TYPED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE GUARDED TYPES VERIFIED] %s\n%!" name)source_guarded_types_theorems;;
