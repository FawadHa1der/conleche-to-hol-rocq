(* The value of the stored zero-field Eq.rec RHS. Its final lambda returns
   the supplied reflexivity minor, retaining all four source annotations. *)
open Con_leche;;
open Set_model_quot;;
open Set_model_eq;;
open Spine_model;;
open Source_eq_signatures;;
open Source_eq_execution;;
let EQ_RULE_TOWER = new_definition
 `eq_ruleTower S u v=st_lamV S(st_typeU S u)(\a. st_lamV S a(\x.
   st_lamV S(c_eqMotiveSpace(st_core S)v a x)(\m.
     st_lamV S(st_app S(st_app S m x)(st_pt S))(\r. r))))`;;
let EQ_RULE_TOWER_TYPE = new_definition
 `eq_ruleTowerType S u v=st_piV S(st_typeU S u)(\a. st_piV S a(\x.
   st_piV S(c_eqMotiveSpace(st_core S)v a x)(\m.
     st_piV S(st_app S(st_app S m x)(st_pt S))(\r. st_app S(st_app S m x)(st_pt S)))))`;;
let EQ_MOTIVE_MINOR_ISTY = prove
 (`!S v a x m. SetTheory S /\ st_mem S x a /\
   st_mem S m(c_eqMotiveSpace(st_core S)v a x) ==>
   st_IsTy S(st_app S(st_app S m x)(st_pt S))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ST_ISTY_OF_MEM_TYPEU THEN EXISTS_TAC `v:num` THEN
  ASM_REWRITE_TAC[st_mem;st_app;st_pt;st_typeU;st_univ] THEN
  MATCH_MP_TAC C_EQMOTIVE_APPLY THEN MAP_EVERY EXISTS_TAC [`a:V`;`x:V`] THEN
  ASM_REWRITE_TAC[GSYM SET_THEORY;GSYM st_mem] THEN
  ASM_SIMP_TAC[st_mem;C_MEM_EQV;GSYM SET_THEORY]);;
let EQ_RULE_TOWER_MEM = prove
 (`!S u v. SetTheory S ==> st_mem S(eq_ruleTower S u v)(eq_ruleTowerType S u v)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[EQ_RULE_TOWER;EQ_RULE_TOWER_TYPE] THEN
  MATCH_MP_TAC ST_LAMV_MEM THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN X_GEN_TAC `a:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC ST_LAMV_MEM THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC ST_LAMV_MEM THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN X_GEN_TAC `m:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC ST_LAMV_MEM THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[EQ_MOTIVE_MINOR_ISTY]);;
let EQ_RULE_TOWER_APP = prove
 (`!S u v a x m r. SetTheory S /\ st_mem S a(st_typeU S u) /\ st_mem S x a /\
   st_mem S m(c_eqMotiveSpace(st_core S)v a x) /\ st_mem S r(st_app S(st_app S m x)(st_pt S)) ==>
   spine_apps S(eq_ruleTower S u v)[a;x;m;r]=r`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EQ_RULE_TOWER;spine_apps;ST_APP_LAMV_ALL]);;
let EQ_REC_VALUE_APP = prove
 (`!S u v a x m r y h. SetTheory S /\ st_mem S a(st_typeU S u) /\ st_mem S x a /\
   st_mem S m(c_eqMotiveSpace(st_core S)v a x) /\ st_mem S r(st_app S(st_app S m x)(st_pt S)) /\
   st_mem S y a /\ st_mem S h(c_eqv(st_core S)x y) ==>
   spine_apps S(c_eqRecV(st_core S)u v)[a;x;m;r;y;h]=r`,
  REWRITE_TAC[spine_apps;SET_THEORY;st_mem;st_app;st_pt;st_typeU;st_univ] THEN
  SIMP_TAC[C_EQRECV_APP]);;
let EQ_RULE_RHS_INTERP = prove
 (`!S env cval phi rho. SetTheory S /\ Env_find env eqName=SOME eqCI /\
   Env_find env eqReflName=SOME e_reflRaw /\
   (!psi. cval eqName psi=c_eqV(st_core S)(psi uParamName)) /\
   (!psi. cval eqReflName psi=st_pt S) ==>
   interp S cval env source_eqRhs phi rho=eq_ruleTower S(phi uParamName)(phi u1ParamName)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_EQ_RHS;SOURCE_EQ_RULE;e_recRaw;HD;rr_rhs;interp;e_u;LEVEL_EVAL;
    EQ_RULE_TOWER;ONE;vpush] THEN
  MATCH_MP_TAC ST_LAMV_CONGR THEN X_GEN_TAC `a:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_LAMV_CONGR THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_SIMP_TAC[SOURCE_EQ_MOTIVE_INTERP] THEN
  MATCH_MP_TAC ST_LAMV_CONGR THEN X_GEN_TAC `m:V` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_SIMP_TAC[e_recMinor;e_ap2;interp;E_REFLCONST_INTERP;e_u;LEVEL_EVAL;
    num_CONV `2`;ONE;vpush;ST_APP_PT]);;
let eq_rule_values_theorems = [
 "EQ_MOTIVE_MINOR_ISTY",EQ_MOTIVE_MINOR_ISTY;
 "EQ_RULE_TOWER_MEM",EQ_RULE_TOWER_MEM;
 "EQ_RULE_TOWER_APP",EQ_RULE_TOWER_APP;
 "EQ_REC_VALUE_APP",EQ_REC_VALUE_APP;
 "EQ_RULE_RHS_INTERP",EQ_RULE_RHS_INTERP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[EQ RULE VALUES VERIFIED] %s\n%!" name)eq_rule_values_theorems;;
