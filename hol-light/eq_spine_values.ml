(* Recover the six Eq.rec domains from graded slots at a non-point result;
   the actual stored RHS needs precisely the first four domains. *)
open Con_leche;;
open Set_model_eq;;
open Spine_model;;
open Source_eq_signatures;;
open Eq_rule_values;;
let EQ_REC_VALUE_MEM = prove
 (`!S u v. SetTheory S ==> st_mem S(c_eqRecV(st_core S)u v)
   (st_piV S(st_typeU S u)(\a. st_piV S a(\x.
     st_piV S(c_eqMotiveSpace(st_core S)v a x)(\m.
       st_piV S(st_app S(st_app S m x)(st_pt S))(\r.
         st_piV S a(\y. st_piV S(c_eqv(st_core S)x y)(\h. st_app S(st_app S m y)h)))))))`,
  SIMP_TAC[ST_PIV_CORE;st_mem;st_typeU;st_univ;st_app;st_pt;GSYM c_eqRecType;C_EQRECV_MEM;SET_THEORY]);;
let EQ_REC_SPINE_DOMAINS = prove
 (`!S u v a x m r y h. SetTheory S /\ spine_slots S(c_eqRecV(st_core S)u v)[a;x;m;r;y;h] /\
   ~(spine_apps S(c_eqRecV(st_core S)u v)[a;x;m;r;y;h]=st_pt S) ==>
   st_mem S a(st_typeU S u) /\ st_mem S x a /\
   st_mem S m(c_eqMotiveSpace(st_core S)v a x) /\ st_mem S r(st_app S(st_app S m x)(st_pt S)) /\
   st_mem S y a /\ st_mem S h(c_eqv(st_core S)x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL[`S:st_ops`;`c_eqRecV(st_core S)u v`;`a:V`;`[x:V;m;r;y;h]`;`st_typeU S u`;
    `\a:V. st_piV S a(\x. st_piV S(c_eqMotiveSpace(st_core S)v a x)(\m.
       st_piV S(st_app S(st_app S m x)(st_pt S))(\r.
         st_piV S a(\y. st_piV S(c_eqv(st_core S)x y)(\h. st_app S(st_app S m y)h)))))`]SPINE_SLOTS_TYPED_CONS)) THEN
  ASM_SIMP_TAC[EQ_REC_VALUE_MEM] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL[`S:st_ops`;`st_app S(c_eqRecV(st_core S)u v)a`;`x:V`;`[m:V;r;y;h]`;`a:V`;
    `\x:V. st_piV S(c_eqMotiveSpace(st_core S)v a x)(\m.
       st_piV S(st_app S(st_app S m x)(st_pt S))(\r.
         st_piV S a(\y. st_piV S(c_eqv(st_core S)x y)(\h. st_app S(st_app S m y)h))))`]SPINE_SLOTS_TYPED_CONS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL[`S:st_ops`;`st_app S(st_app S(c_eqRecV(st_core S)u v)a)x`;
    `m:V`;`r:V`;`y:V`;`h:V`;`c_eqMotiveSpace(st_core S)v a x`;
    `\m:V. st_app S(st_app S m x)(st_pt S)`;`\m:V. \r:V. a:V`;
    `\m:V. \r:V. \y:V. c_eqv(st_core S)x y`;
    `\m:V. \r:V. \y:V. \h:V. st_app S(st_app S m y)h`]SPINE_SLOTS_FOUR)) THEN ASM_REWRITE_TAC[]);;
let EQ_MOTIVE_SPACE_ISTY = prove
 (`!S v a x. SetTheory S ==> st_IsTy S(c_eqMotiveSpace(st_core S)v a x)`,
  SIMP_TAC[SOURCE_EQ_MOTIVE_SPACE;ST_ISTY_PIV]);;
let EQ_RULE_TOWER_SLOTS = prove
 (`!S u v a x m r. SetTheory S /\ st_mem S a(st_typeU S u) /\ st_mem S x a /\
   st_mem S m(c_eqMotiveSpace(st_core S)v a x) /\ st_mem S r(st_app S(st_app S m x)(st_pt S)) ==>
   spine_slots S(eq_ruleTower S u v)[a;x;m;r]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL[`S:st_ops`;`eq_ruleTower S u v`;`a:V`;`x:V`;`m:V`;`r:V`;`st_typeU S u`;
    `\a:V. a:V`;`\a:V. \x:V. c_eqMotiveSpace(st_core S)v a x`;
    `\a:V. \x:V. \m:V. st_app S(st_app S m x)(st_pt S)`;
    `\a:V. \x:V. \m:V. \r:V. st_app S(st_app S m x)(st_pt S)`]SPINE_SLOTS_FOUR_TYPED)) THEN
  ASM_SIMP_TAC[GSYM EQ_RULE_TOWER_TYPE;EQ_RULE_TOWER_MEM;ST_ISTY_TYPEU;EQ_MOTIVE_MINOR_ISTY;
    EQ_MOTIVE_SPACE_ISTY] THEN ANTS_TAC THENL [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU;EQ_MOTIVE_MINOR_ISTY];MESON_TAC[]]);;
let eq_spine_values_theorems = [
 "EQ_REC_VALUE_MEM",EQ_REC_VALUE_MEM;
 "EQ_REC_SPINE_DOMAINS",EQ_REC_SPINE_DOMAINS;
 "EQ_MOTIVE_SPACE_ISTY",EQ_MOTIVE_SPACE_ISTY;
 "EQ_RULE_TOWER_SLOTS",EQ_RULE_TOWER_SLOTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[EQ SPINE VALUES VERIFIED] %s\n%!" name)eq_spine_values_theorems;;
