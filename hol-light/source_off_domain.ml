(* Applications outside a constructor telescope's domain are concrete primitive
   set operations. These laws will support hole-carrier monotonicity even for
   ill-fitting spines; they do not invent a default semantic operation. *)
open Con_leche;;
open Set_theory_core;;
open Spine_model;;
let SOURCE_CORE_APP_EMPTY = prove
 (`!C x. SetTheoryCore(C:A set_core) ==> c_app C(c_empty C)x=c_empty C`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(c_empty(C:A set_core)=c_pt C)` ASSUME_TAC THENL [ASM_MESON_TAC[C_PT_NE_EMPTY];ALL_TAC] THEN
  ASM_REWRITE_TAC[c_app] THEN MATCH_MP_TAC C_EXT THEN EXISTS_TAC `C:A set_core` THEN
  ASM_SIMP_TAC[C_MEM_UNION;C_MEM_SEP;C_NOT_MEM_EMPTY]);;
let SOURCE_CORE_APP_GRAPH_OFF = prove
 (`!C f A x. SetTheoryCore(C:V set_core) /\ ~c_mem C x A ==> c_app C(c_graph C f A)x=c_empty C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[c_app;C_GRAPH_NE_PT] THEN
  MATCH_MP_TAC C_EXT THEN EXISTS_TAC `C:V set_core` THEN
  ASM_SIMP_TAC[C_MEM_UNION;C_MEM_SEP;C_NOT_MEM_EMPTY;C_MEM_GRAPH;C_KPAIR_INJ] THEN ASM_MESON_TAC[]);;
let SOURCE_APP_EMPTY = prove
 (`!S x. SetTheory S ==> st_app S(st_empty S)x=st_empty S`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[ST_EMPTY_CORE;st_app] THEN
  ASM_MESON_TAC[SOURCE_CORE_APP_EMPTY;SET_THEORY]);;
let SOURCE_APPS_EMPTY = prove
 (`!xs S. SetTheory S ==> spine_apps S(st_empty S)xs=st_empty S`,
  LIST_INDUCT_TAC THEN ASM_SIMP_TAC[spine_apps;SOURCE_APP_EMPTY]);;
let SOURCE_LAMV_POINT_BODY = prove
 (`!S A f x. SetTheory S /\ st_lamV S A f=st_pt S /\ st_mem S x A ==> f x=st_pt S`,
  MESON_TAC[ST_APP_LAMV_ALL;SPINE_APP_PT]);;
let SOURCE_LAMV_POINT_IFF = prove
 (`!S A f. SetTheory S ==> (st_lamV S A f=st_pt S <=> !x. st_mem S x A ==> f x=st_pt S)`,
  MESON_TAC[SOURCE_LAMV_POINT_BODY;ST_LAMV_TRUE]);;
let SOURCE_APP_GRAPH_OFF = prove
 (`!S A f x. SetTheory S /\ ~st_mem S x A ==> st_app S(st_graph S A f)x=st_empty S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[ST_GRAPH_CORE;ST_EMPTY_CORE;st_app] THEN
  ASM_MESON_TAC[SOURCE_CORE_APP_GRAPH_OFF;SET_THEORY;st_mem]);;
let SOURCE_LAMV_OFF = prove
 (`!S A f x. SetTheory S /\ ~st_mem S x A ==>
   st_app S(st_lamV S A f)x=if st_lamV S A f=st_pt S then st_pt S else st_empty S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[SPINE_APP_PT];
    SUBGOAL_THEN `~(!x. st_mem S x A ==> f x=st_pt S)` ASSUME_TAC THENL
     [ASM_MESON_TAC[ST_LAMV_TRUE];ASM_SIMP_TAC[ST_LAMV_FALSE;SOURCE_APP_GRAPH_OFF]]]);;
let source_off_domain_theorems = [
 "SOURCE_CORE_APP_EMPTY",SOURCE_CORE_APP_EMPTY;
 "SOURCE_CORE_APP_GRAPH_OFF",SOURCE_CORE_APP_GRAPH_OFF;
 "SOURCE_APP_EMPTY",SOURCE_APP_EMPTY;
 "SOURCE_APPS_EMPTY",SOURCE_APPS_EMPTY;
 "SOURCE_LAMV_POINT_BODY",SOURCE_LAMV_POINT_BODY;
 "SOURCE_LAMV_POINT_IFF",SOURCE_LAMV_POINT_IFF;
 "SOURCE_APP_GRAPH_OFF",SOURCE_APP_GRAPH_OFF;
 "SOURCE_LAMV_OFF",SOURCE_LAMV_OFF];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE OFF DOMAIN VERIFIED] %s\n%!" name)source_off_domain_theorems;;
