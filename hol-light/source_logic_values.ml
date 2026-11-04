(* Derived set-model facts used to realize the accepted logical axioms. *)
open Con_leche;;
let SOURCE_POINT_PI = prove
 (`!S A B. SetTheory S /\ (!a. st_mem S a A ==> st_mem S (st_pt S)(B a)) /\
   (!a. st_mem S a A ==> st_IsTy S (B a)) ==> st_mem S (st_pt S)(st_piV S A B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_lamV S A (\x:V. st_pt S)=st_pt S` (SUBST1_TAC o SYM) THENL
   [MATCH_MP_TAC ST_LAMV_TRUE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ST_LAMV_MEM THEN ASM_REWRITE_TAC[]]);;
let SOURCE_PROP_MEMBER_POINT = prove
 (`!S A x. SetTheory S /\ st_mem S A (st_typeU S 0) /\ st_mem S x A ==> x=st_pt S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[st_typeU] THEN MESON_TAC[ST_MEM_UNIV_ZERO]);;
let SOURCE_PROP_ARROWS_EQUAL = prove
 (`!S A B f g. SetTheory S /\ st_mem S A(st_typeU S 0) /\ st_mem S B(st_typeU S 0) /\
   st_mem S f (st_piV S A (\x:V. B)) /\ st_mem S g (st_piV S B (\x:V. A)) ==> A=B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ST_EXT THEN EXISTS_TAC `S:st_ops` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:V` THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`S:st_ops`;`A:V`;`\x:V. (B:V)`;`f:V`;`x:V`] ST_APP_MEM_PIV_ALL);
    MP_TAC(ISPECL [`S:st_ops`;`B:V`;`\x:V. (A:V)`;`g:V`;`x:V`] ST_APP_MEM_PIV_ALL)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [ASM_MESON_TAC[ISPECL [`S:st_ops`;`A:V`;`x:V`] SOURCE_PROP_MEMBER_POINT;
      ISPECL [`S:st_ops`;`B:V`;`st_app S (f:V) x`] SOURCE_PROP_MEMBER_POINT];
    ASM_MESON_TAC[ISPECL [`S:st_ops`;`B:V`;`x:V`] SOURCE_PROP_MEMBER_POINT;
      ISPECL [`S:st_ops`;`A:V`;`st_app S (g:V) x`] SOURCE_PROP_MEMBER_POINT]]);;
let SOURCE_TRUTH_TYPEU = prove
 (`!S P. SetTheory S ==> st_mem S (st_truthVal S P)(st_typeU S 0)`,
  REWRITE_TAC[st_typeU; ST_TRUTHVAL_MEM_UNIV_ZERO]);;
let SOURCE_TRUTH_ISTY = prove
 (`!S P. SetTheory S ==> st_IsTy S (st_truthVal S P)`,
  MESON_TAC[SOURCE_TRUTH_TYPEU; ST_ISTY_OF_MEM_TYPEU]);;
let SOURCE_EQV_TYPEU = prove
 (`!S a:V b:V. SetTheory S ==> st_mem S (st_eqv S a b)(st_typeU S 0)`,
  REWRITE_TAC[st_eqv; SOURCE_TRUTH_TYPEU]);;
let SOURCE_LOGIC_EQV_ISTY = prove
 (`!S a:V b:V. SetTheory S ==> st_IsTy S (st_eqv S a b)`,
  REWRITE_TAC[st_eqv; SOURCE_TRUTH_ISTY]);;
let source_logic_values_theorems = [
 "SOURCE_POINT_PI",SOURCE_POINT_PI;
 "SOURCE_PROP_MEMBER_POINT",SOURCE_PROP_MEMBER_POINT;
 "SOURCE_PROP_ARROWS_EQUAL",SOURCE_PROP_ARROWS_EQUAL;
 "SOURCE_TRUTH_TYPEU",SOURCE_TRUTH_TYPEU;
 "SOURCE_TRUTH_ISTY",SOURCE_TRUTH_ISTY;
 "SOURCE_EQV_TYPEU",SOURCE_EQV_TYPEU;
 "SOURCE_LOGIC_EQV_ISTY",SOURCE_LOGIC_EQV_ISTY];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE LOGIC VALUES VERIFIED] %s\n%!" name) source_logic_values_theorems;;
