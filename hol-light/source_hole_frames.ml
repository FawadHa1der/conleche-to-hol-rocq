(* Semantic frame relations for the positive fields of general inductive
   blocks. Expressions are closed readings: free variables are not interpreted
   as semantic holes, and their source closing bridge is proved separately. *)
open Con_leche;;
open Spine_model;;
open Graded_eta;;
let SOURCE_SHIFT_HOLE = new_recursive_definition num_RECURSION
 `(!p:num->bool. source_shiftHole p 0 <=> F) /\ (!p n. source_shiftHole p(SUC n) <=> p n)`;;
let SOURCE_NO_HOLES = new_recursive_definition expr_RECURSION
 `(!p i. source_noHoles p(EBVar i) <=> ~p i) /\
  (!p i ty. source_noHoles p(EFVar i ty) <=> F) /\
  (!p u. source_noHoles p(ESort u) <=> T) /\
  (!p c us. source_noHoles p(EConst c us) <=> T) /\
  (!p f a. source_noHoles p(EApp f a) <=> source_noHoles p f /\ source_noHoles p a) /\
  (!p A b. source_noHoles p(ELam A b) <=> source_noHoles p A /\ source_noHoles(source_shiftHole p)b) /\
  (!p A b. source_noHoles p(EForall A b) <=> source_noHoles p A /\ source_noHoles(source_shiftHole p)b) /\
  (!p A v b. source_noHoles p(ELet A v b) <=> source_noHoles p A /\ source_noHoles p v /\ source_noHoles(source_shiftHole p)b) /\
  (!p l. source_noHoles p(ELit l) <=> T) /\
  (!p sn i e. source_noHoles p(EProj sn i e) <=> source_noHoles p e)`;;
let SOURCE_AGREE_OFF = new_definition
 `source_agreeOff p(rho:num->V)rho' <=> !i. ~p i ==> rho i=rho' i`;;
let SOURCE_AGREES_OFF = new_definition
 `source_agreesOff (r:(num->V)->(num->V)->bool)p <=> !rho rho'. r rho rho' ==> source_agreeOff p rho rho'`;;
let SOURCE_SUBSET_V = new_definition
 `source_subsetV S a b <=> !x. st_mem S x a ==> st_mem S x b`;;
let SOURCE_MONO_ON = new_definition
 `source_monoOn S cval env phi r e <=> !rho rho'. r rho rho' ==>
   source_subsetV S(interp S cval env e phi rho)(interp S cval env e phi rho')`;;
let SOURCE_CONST_ON = new_definition
 `source_constOn S cval env phi r e <=> !rho rho'. r rho rho' ==>
   interp S cval env e phi rho=interp S cval env e phi rho'`;;
let SOURCE_UNDER_REL = new_definition
 `source_underRel S cval env phi r A s s' <=> ?x rho rho'.
   s=vpush x rho /\ s'=vpush x rho' /\ r rho rho' /\ st_mem S x(interp S cval env A phi rho)`;;
let SOURCE_AGREE_OFF_PUSH = prove
 (`!p rho rho' x. source_agreeOff p rho rho' ==> source_agreeOff(source_shiftHole p)(vpush x rho)(vpush x rho')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_AGREE_OFF] THEN DISCH_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[SOURCE_SHIFT_HOLE;vpush]);;
let SOURCE_AGREES_OFF_UNDER = prove
 (`!S cval env phi r p A. source_agreesOff r p ==>
   source_agreesOff(source_underRel S cval env phi r A)(source_shiftHole p)`,
  REWRITE_TAC[SOURCE_AGREES_OFF;SOURCE_UNDER_REL] THEN MESON_TAC[SOURCE_AGREE_OFF_PUSH]);;
let SOURCE_NO_HOLES_READING = prove
 (`!e S cval env phi p rho rho'. source_noHoles p e /\ source_agreeOff p rho rho' ==>
   interp S cval env e phi rho=interp S cval env e phi rho'`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_NO_HOLES;interp;SOURCE_AGREE_OFF] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_NO_HOLES];
    REWRITE_TAC[interp];
    REWRITE_TAC[interp];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NO_HOLES] THEN STRIP_TAC THEN
    REWRITE_TAC[interp] THEN BINOP_TAC THEN ASM_MESON_TAC[];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NO_HOLES] THEN STRIP_TAC THEN
    REWRITE_TAC[interp] THEN
    SUBGOAL_THEN `interp S cval env a0 phi rho=interp S cval env a0 phi rho'` SUBST1_TAC THENL
     [ASM_MESON_TAC[];MATCH_MP_TAC ST_LAMV_CONGR THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[SOURCE_AGREE_OFF_PUSH]];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NO_HOLES] THEN STRIP_TAC THEN
    REWRITE_TAC[interp] THEN
    SUBGOAL_THEN `interp S cval env a0 phi rho=interp S cval env a0 phi rho'` SUBST1_TAC THENL
     [ASM_MESON_TAC[];MATCH_MP_TAC ST_PIV_CONGR THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[SOURCE_AGREE_OFF_PUSH]];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NO_HOLES] THEN STRIP_TAC THEN
    REWRITE_TAC[interp] THEN
    SUBGOAL_THEN `interp S cval env a1 phi rho=interp S cval env a1 phi rho'` SUBST1_TAC THENL
     [ASM_MESON_TAC[];ASM_MESON_TAC[SOURCE_AGREE_OFF_PUSH]];
    REWRITE_TAC[interp];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NO_HOLES] THEN STRIP_TAC THEN
    REWRITE_TAC[interp] THEN AP_TERM_TAC THEN ASM_MESON_TAC[]]);;
let SOURCE_CONST_ON_NO_HOLES = prove
 (`!S cval env phi r p e. source_agreesOff r p /\ source_noHoles p e ==> source_constOn S cval env phi r e`,
  REWRITE_TAC[SOURCE_AGREES_OFF;SOURCE_CONST_ON] THEN MESON_TAC[SOURCE_NO_HOLES_READING]);;
let SOURCE_CONST_ON_MONO = prove
 (`!S cval env phi r e. source_constOn S cval env phi r e ==> source_monoOn S cval env phi r e`,
  REWRITE_TAC[SOURCE_CONST_ON;SOURCE_MONO_ON;SOURCE_SUBSET_V] THEN MESON_TAC[]);;
let SOURCE_MONO_ON_EQUAL = prove
 (`!S cval env phi r q a b. (!rho rho'. r rho rho' ==> q rho /\ q rho') /\
   (!rho. q rho ==> interp S cval env a phi rho=interp S cval env b phi rho) /\
   source_monoOn S cval env phi r b ==> source_monoOn S cval env phi r a`,
  REWRITE_TAC[SOURCE_MONO_ON;SOURCE_SUBSET_V] THEN MESON_TAC[]);;
let SOURCE_PIV_SUBSET_MONO = prove
 (`!S A B D. SetTheory S /\ (!x. st_mem S x A ==> source_subsetV S(B x)(D x)) /\
   (!x. st_mem S x A ==> st_IsTy S(B x)) /\ (!x. st_mem S x A ==> st_IsTy S(D x)) ==>
   source_subsetV S(st_piV S A B)(st_piV S A D)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_SUBSET_V] THEN X_GEN_TAC `f:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN `st_lamV S A(\x. st_app S f x)=f` (fun th->GEN_REWRITE_TAC LAND_CONV[GSYM th]) THENL
   [ASM_MESON_TAC[ST_LAMV_ETA];
    MATCH_MP_TAC ST_LAMV_MEM THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_SUBSET_V;ST_APP_MEM_PIV_ALL]]);;
let SOURCE_FIBRES_TYPED_ON = new_definition
 `source_fibresTypedOn S cval env phi r A B <=> !rho rho'. r rho rho' ==>
   (!x. st_mem S x(interp S cval env A phi rho) ==> st_IsTy S(interp S cval env B phi(vpush x rho))) /\
   (!x. st_mem S x(interp S cval env A phi rho') ==> st_IsTy S(interp S cval env B phi(vpush x rho')))`;;
let SOURCE_MONO_ON_PI = prove
 (`!S cval env phi r A B. SetTheory S /\ source_constOn S cval env phi r A /\
   source_monoOn S cval env phi(source_underRel S cval env phi r A)B /\ source_fibresTypedOn S cval env phi r A B ==>
   source_monoOn S cval env phi r(EForall A B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CONST_ON;SOURCE_MONO_ON;SOURCE_FIBRES_TYPED_ON] THEN
  STRIP_TAC THEN MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho':num->V`] THEN DISCH_TAC THEN REWRITE_TAC[interp] THEN
  SUBGOAL_THEN `interp S cval env A phi rho'=interp S cval env A phi rho` SUBST1_TAC THENL
   [ASM_MESON_TAC[];MATCH_MP_TAC SOURCE_PIV_SUBSET_MONO THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_UNDER_REL]]);;
let source_hole_frames_theorems = [
 "SOURCE_AGREE_OFF_PUSH",SOURCE_AGREE_OFF_PUSH;
 "SOURCE_AGREES_OFF_UNDER",SOURCE_AGREES_OFF_UNDER;
 "SOURCE_NO_HOLES_READING",SOURCE_NO_HOLES_READING;
 "SOURCE_CONST_ON_NO_HOLES",SOURCE_CONST_ON_NO_HOLES;
 "SOURCE_CONST_ON_MONO",SOURCE_CONST_ON_MONO;
 "SOURCE_MONO_ON_EQUAL",SOURCE_MONO_ON_EQUAL;
 "SOURCE_PIV_SUBSET_MONO",SOURCE_PIV_SUBSET_MONO;
 "SOURCE_MONO_ON_PI",SOURCE_MONO_ON_PI];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HOLE FRAMES VERIFIED] %s\n%!" name)source_hole_frames_theorems;;
