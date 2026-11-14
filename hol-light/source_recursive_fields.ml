(* Bounded occurrence supports for recursive source fields.  An occurrence
   retains the actual curried argument list, so proof-valued index tuples
   are never inverted.  These are the semantic induction lemmas used by
   positivity; they do not assert that acceptance already supplies a
   stored-container presentation. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_universe;;
open Set_theory_sigma;;
open Set_theory_family;;
open Set_model_ops;;
open Source_hole_frames;;
open Source_hole_spines;;
let SOURCE_OCC_HOLDS = new_definition
 `source_occHolds S (rho:num->V) (occ:num#V list#V) <=>
   st_mem S (SND(SND occ)) (spine_apps S (rho(FST occ)) (FST(SND occ)))`;;
let SOURCE_OCC_ADM = new_definition
 `source_occAdm (q:num->num->bool) (occ:num#V list#V) <=> q(FST occ)(LENGTH(FST(SND occ)))`;;
let SOURCE_OCC_DOWN = new_definition
 `source_occDown (occ:num#V list#V) = (PRE(FST occ),SND occ)`;;
let SOURCE_SHIFT_OCC = new_recursive_definition num_RECURSION
 `(!q:num->num->bool. !n. source_shiftOcc q 0 n <=> F) /\
  (!q i n. source_shiftOcc q (SUC i) n <=> q i n)`;;
let SOURCE_SMALL_AT = new_definition
 `source_smallAt S w x <=> (~(w=0) ==> st_mem S x(st_tg S w))`;;
let SOURCE_UNDER_BOTH = new_definition
 `source_underBoth S cval env phi r A s s' <=> ?x rho rho'.
   s=vpush x rho /\ s'=vpush x rho' /\ r rho rho' /\
   st_mem S x(interp S cval env A phi rho) /\ st_mem S x(interp S cval env A phi rho')`;;
let SOURCE_FIELD_ACC = new_definition
 `source_fieldAcc S cval env phi w q r bound e <=> !rho rho0. r rho rho0 ==> !x.
   source_smallAt S w x /\ st_mem S x(interp S cval env e phi rho) ==>
   ?b g:V->num#V list#V. c_subset(st_core S)b(bound rho) /\
    (!j. st_mem S j b ==> source_occAdm q(g j) /\ source_occHolds S rho(g j)) /\
    !rho'. r rho rho' /\ (!j. st_mem S j b ==> source_occHolds S rho'(g j)) ==>
      st_mem S x(interp S cval env e phi rho')`;;
let SOURCE_FIELD_SIZE = new_definition
 `source_fieldSize S w (r:(num->V)->(num->V)->bool) bound <=> !rho rho0. r rho rho0 ==> source_smallAt S w(bound rho)`;;
let SOURCE_FIELD_PT = new_definition
 `source_fieldPt S cval env phi r e <=> !rho rho'. r rho rho' /\
   st_mem S(st_pt S)(interp S cval env e phi rho) ==>
   st_mem S(st_pt S)(interp S cval env e phi rho')`;;
let SOURCE_OCC_PT_FREE = new_definition
 `source_occPtFree S q (r:(num->V)->(num->V)->bool) <=> !rho rho0. r rho rho0 ==> !i vs.
   q i(LENGTH vs) ==> ~st_mem S(st_pt S)(spine_apps S(rho i)vs)`;;
let SOURCE_OCC_PUSH_DOWN = prove
 (`!S rho x occ. ~(FST(occ:num#V list#V)=0) ==>
   (source_occHolds S(vpush x rho)occ <=> source_occHolds S rho(source_occDown occ))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OCC_HOLDS;SOURCE_OCC_DOWN;FST;SND] THEN
  SPEC_TAC(`FST(occ:num#V list#V)`,`i:num`) THEN INDUCT_TAC THEN REWRITE_TAC[vpush;PRE]);;
let SOURCE_OCC_SHIFT_DOWN = prove
 (`!q occ. source_occAdm(source_shiftOcc q)(occ:num#V list#V) ==>
   ~(FST occ=0) /\ source_occAdm q(source_occDown occ)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OCC_ADM;SOURCE_OCC_DOWN;FST;SND] THEN
  SPEC_TAC(`FST(occ:num#V list#V)`,`i:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[SOURCE_SHIFT_OCC;PRE;NOT_SUC]);;
let SOURCE_OCC_PT_FREE_UNDER = prove
 (`!S cval env phi q r A. source_occPtFree S q r ==>
   source_occPtFree S(source_shiftOcc q)(source_underBoth S cval env phi r A)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OCC_PT_FREE;SOURCE_UNDER_BOTH] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[SOURCE_SHIFT_OCC;vpush] THEN ASM_MESON_TAC[]);;
let SOURCE_SMALL_PT = prove
 (`!S w. SetTheory S ==> source_smallAt S w(st_pt S)`,
  REWRITE_TAC[SOURCE_SMALL_AT;SET_THEORY;st_mem;st_tg;st_pt] THEN
  MESON_TAC[C_TG_PT_MEM;C_TG_POS;C_EMPTY_MEM_TG]);;
let SOURCE_FIELD_ACC_CONST = prove
 (`!S cval env phi w q r e. SetTheory S /\ source_constOn S cval env phi r e ==>
   source_fieldAcc S cval env phi w q r(\rho. st_empty S)e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CONST_ON;SOURCE_FIELD_ACC] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`st_empty S`;`\j:V. (0,([]:V list),st_empty S)`] THEN
  ASM_SIMP_TAC[c_subset;GSYM st_mem;ST_NOT_MEM_EMPTY] THEN ASM_MESON_TAC[]);;
let SOURCE_FIELD_ACC_EQUAL = prove
 (`!S cval env phi w q r p bound e f.
   (!rho rho'. r rho rho' ==> p rho /\ p rho') /\
   (!rho. p rho ==> interp S cval env e phi rho=interp S cval env f phi rho) /\
   source_fieldAcc S cval env phi w q r bound f ==>
   source_fieldAcc S cval env phi w q r bound e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FIELD_ACC] THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho0:num->V`] THEN DISCH_TAC THEN
  X_GEN_TAC `x:V` THEN STRIP_TAC THEN
  UNDISCH_TAC `source_fieldAcc S cval env phi w q r bound f` THEN
  REWRITE_TAC[SOURCE_FIELD_ACC] THEN DISCH_THEN(MP_TAC o SPECL[`rho:num->V`;`rho0:num->V`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:V`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:V`(X_CHOOSE_THEN `g:V->num#V list#V` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`b:V`;`g:V->num#V list#V`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_FIELD_ACC_HOLE = prove
 (`!S cval env phi w q r h es. SetTheory S /\ q h(LENGTH es) /\
   ALL(source_constOn S cval env phi r)es ==>
   source_fieldAcc S cval env phi w q r(\rho. c_unit(st_core S))(mkAppN(EBVar h)es)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FIELD_ACC] THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho0:num->V`] THEN DISCH_TAC THEN X_GEN_TAC `x:V` THEN
  REWRITE_TAC[SPINE_INTERP_APPS;interp] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`c_unit(st_core S)`;`\j:V. ((h:num),MAP(\e. interp S cval env e phi rho)es,(x:V))`] THEN
  REWRITE_TAC[c_subset] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_OCC_ADM;SOURCE_OCC_HOLDS;FST;SND;LENGTH_MAP];ALL_TAC] THEN
  X_GEN_TAC `rho':num->V` THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP(\e. interp S cval env e phi rho')es=MAP(\e. interp S cval env e phi rho)es` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SOURCE_CONST_MAP_READING THEN EXISTS_TAC `r:(num->V)->(num->V)->bool` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `st_pt S`) THEN
    ASM_SIMP_TAC[st_mem;st_pt;c_unit;C_MEM_SING;GSYM SET_THEORY;SOURCE_OCC_HOLDS;FST;SND]]);;
let SOURCE_FIELD_PT_CONST = prove
 (`!S cval env phi r e. source_constOn S cval env phi r e ==> source_fieldPt S cval env phi r e`,
  REWRITE_TAC[SOURCE_CONST_ON;SOURCE_FIELD_PT] THEN MESON_TAC[]);;
let SOURCE_FIELD_PT_HOLE = prove
 (`!S cval env phi q r h es. source_occPtFree S q r /\ q h(LENGTH es) ==>
   source_fieldPt S cval env phi r(mkAppN(EBVar h)es)`,
  REWRITE_TAC[SOURCE_OCC_PT_FREE;SOURCE_FIELD_PT;SPINE_INTERP_APPS;interp] THEN
  MESON_TAC[LENGTH_MAP]);;
let SOURCE_MEM_PIV_OF_APP = prove
 (`!S A B D f. SetTheory S /\ st_mem S f(st_piV S A B) /\
   (!x. st_mem S x A ==> st_IsTy S(B x)) /\
   (!x. st_mem S x A ==> st_IsTy S(D x)) /\
   (!x. st_mem S x A ==> st_mem S(st_app S f x)(D x)) ==>
   st_mem S f(st_piV S A D)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_lamV S A(\x. st_app S f x)=f` (fun th->GEN_REWRITE_TAC LAND_CONV[GSYM th]) THENL
   [ASM_MESON_TAC[ST_LAMV_ETA];MATCH_MP_TAC ST_LAMV_MEM THEN ASM_REWRITE_TAC[]]);;
let SOURCE_PT_MEM_PIV = prove
 (`!S A B. SetTheory S /\ (!x. st_mem S x A ==> st_IsTy S(B x)) ==>
   (st_mem S(st_pt S)(st_piV S A B) <=> !x. st_mem S x A ==> st_mem S(st_pt S)(B x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[ST_APP_MEM_PIV_ALL;ST_APP_PT];
    DISCH_TAC THEN MP_TAC(ISPECL[`S:st_ops`;`A:V`;`B:V->V`;`\x:V. st_pt S`] ST_LAMV_MEM) THEN
    ASM_SIMP_TAC[ST_LAMV_TRUE]]);;
let SOURCE_FIELD_PT_PI = prove
 (`!S cval env phi r A B. SetTheory S /\ source_constOn S cval env phi r A /\
   source_fibresTypedOn S cval env phi r A B /\
   source_fieldPt S cval env phi(source_underBoth S cval env phi r A)B ==>
   source_fieldPt S cval env phi r(EForall A B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FIELD_PT] THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho':num->V`] THEN REWRITE_TAC[interp] THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S cval env A phi rho'=interp S cval env A phi rho` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONST_ON];ALL_TAC] THEN
  SUBGOAL_THEN `!x. st_mem S x(interp S cval env A phi rho') ==>
    st_IsTy S(interp S cval env B phi(vpush x rho'))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FIBRES_TYPED_ON];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_PT_MEM_PIV] THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  UNDISCH_TAC `source_fieldPt S cval env phi(source_underBoth S cval env phi r A)B` THEN
  REWRITE_TAC[SOURCE_FIELD_PT] THEN DISCH_THEN(MP_TAC o SPECL[`vpush x rho`;`vpush x rho'`]) THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_UNDER_BOTH] THEN MAP_EVERY EXISTS_TAC[`x:V`;`rho:num->V`;`rho':num->V`] THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL[`S:st_ops`;`interp S cval env A phi rho`;`\x:V. interp S cval env B phi(vpush x rho)`;
      `st_pt S`;`x:V`] ST_APP_MEM_PIV_ALL) THEN ASM_SIMP_TAC[ST_APP_PT]]);;
let source_recursive_fields_theorems = [
 "SOURCE_OCC_PUSH_DOWN",SOURCE_OCC_PUSH_DOWN;
 "SOURCE_OCC_SHIFT_DOWN",SOURCE_OCC_SHIFT_DOWN;
 "SOURCE_OCC_PT_FREE_UNDER",SOURCE_OCC_PT_FREE_UNDER;
 "SOURCE_SMALL_PT",SOURCE_SMALL_PT;
 "SOURCE_FIELD_ACC_CONST",SOURCE_FIELD_ACC_CONST;
 "SOURCE_FIELD_ACC_EQUAL",SOURCE_FIELD_ACC_EQUAL;
 "SOURCE_FIELD_ACC_HOLE",SOURCE_FIELD_ACC_HOLE;
 "SOURCE_FIELD_PT_CONST",SOURCE_FIELD_PT_CONST;
 "SOURCE_FIELD_PT_HOLE",SOURCE_FIELD_PT_HOLE;
 "SOURCE_MEM_PIV_OF_APP",SOURCE_MEM_PIV_OF_APP;
 "SOURCE_PT_MEM_PIV",SOURCE_PT_MEM_PIV;
 "SOURCE_FIELD_PT_PI",SOURCE_FIELD_PT_PI];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE FIELDS VERIFIED] %s\n%!" name)source_recursive_fields_theorems;;
