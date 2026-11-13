(* A nonpoint graph retains its exact domain. Thus a graded application of
   a concrete semantic lambda must use that domain, without a runtime test. *)
open Con_leche;;
open Spine_model;;
let SOURCE_LAMV_NONPOINT_GRAPH = prove
 (`!S A f. SetTheory S /\ ~(st_lamV S A f=st_pt S) ==>
   st_lamV S A f=st_graph S A f`,
  MESON_TAC[ST_LAMV_TRUE;ST_LAMV_FALSE]);;
let SOURCE_LAMV_SLOT_DOMAIN = prove
 (`!S A f x. SetTheory S /\ ~(st_lamV S A f=st_pt S) /\
   (?p D B. st_mem S(st_lamV S A f)(st_piR S p D B) /\ st_mem S x D) ==>
   st_mem S x A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_lamV S A f=st_graph S A f` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LAMV_NONPOINT_GRAPH];ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S(st_lamV S A f)(st_piSet S A(\y. st_upair S(f y)(f y)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ST_GRAPH_MEM_PISET THEN
    ASM_SIMP_TAC[ST_MEM_UPAIR];ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S(st_lamV S A f)(st_piSet S D B)` ASSUME_TAC THENL
   [ASM_CASES_TAC `p:bool` THEN
    UNDISCH_TAC `st_mem S(st_lamV S A f)(st_piR S p D B)` THEN
    ASM_SIMP_TAC[st_piR;ST_ITEV_TRUE;ST_ITEV_FALSE;ST_MEM_TRUTHVAL] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `A:V=D` SUBST1_TAC THENL
   [MATCH_MP_TAC SPINE_PISET_DOMAIN THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`\y:V. st_upair S(f y)(f y)`;`B:V->V`;`st_lamV S A f`] THEN
    ASM_REWRITE_TAC[];ASM_REWRITE_TAC[]]);;
let SOURCE_LAMV_SLOTS_CONS = prove
 (`!S A f x xs. SetTheory S /\ spine_slots S(st_lamV S A f)(CONS x xs) /\
   ~(spine_apps S(st_lamV S A f)(CONS x xs)=st_pt S) ==>
   st_mem S x A /\ spine_slots S(f x)xs /\
   ~(spine_apps S(f x)xs=st_pt S) /\ st_app S(st_lamV S A f)x=f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S x A` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LAMV_SLOT_DOMAIN THEN EXISTS_TAC `f:V->V` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SPINE_APPS_NE_PT];ASM_MESON_TAC[spine_slots]];ALL_TAC] THEN
  SUBGOAL_THEN `st_app S(st_lamV S A f)x=f x` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ST_APP_LAMV_ALL];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[spine_slots;spine_apps]);;
let source_lam_slots_theorems=[
 "SOURCE_LAMV_NONPOINT_GRAPH",SOURCE_LAMV_NONPOINT_GRAPH;
 "SOURCE_LAMV_SLOT_DOMAIN",SOURCE_LAMV_SLOT_DOMAIN;
 "SOURCE_LAMV_SLOTS_CONS",SOURCE_LAMV_SLOTS_CONS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE LAM SLOTS VERIFIED] %s\n%!" name)source_lam_slots_theorems;;
