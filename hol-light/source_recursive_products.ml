(* The product case of occurrence accessibility.  Smallness is recovered
   from a non-proof function's actual graph.  If the domain is too large,
   the function is necessarily the proof point; that case uses point
   stability, not an invalid graph or dependent-product inversion. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_universe;;
open Set_theory_sigma;;
open Set_theory_family;;
open Set_model_ops;;
open Source_recursive_fields;;
let SOURCE_SMALL_PISET = prove
 (`!C u A B f. SetTheoryCore(C:V set_core) /\ c_tg_universe C u /\
   c_mem C f u /\ c_mem C f(c_piSet C A B) ==>
   c_mem C A u /\ !x. c_mem C x A ==> c_mem C(c_app C f x)u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:V. c_mem C x A ==> c_mem C(c_kpair C x(c_app C f x))f` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `c_graph C(\x:V. c_app C f x)A=f` (fun th->GEN_REWRITE_TAC RAND_CONV[GSYM th]) THENL
     [ASM_MESON_TAC[C_GRAPH_APP_EQ];ASM_SIMP_TAC[C_MEM_GRAPH] THEN ASM_MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `c_mem (C:V set_core)(c_union C(c_union C f))u` ASSUME_TAC THENL
   [ASM_MESON_TAC[C_TG_UNION_MEM];ALL_TAC] THEN CONJ_TAC THENL
   [MATCH_MP_TAC C_TG_SUBSET_MEM THEN EXISTS_TAC `c_union (C:V set_core)(c_union C f)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[C_MEM_UNION] THEN
    EXISTS_TAC `c_sing (C:V set_core)x` THEN CONJ_TAC THENL
     [EXISTS_TAC `c_kpair (C:V set_core)x(c_app C f x)` THEN ASM_SIMP_TAC[c_kpair;C_MEM_PAIR];
      ASM_SIMP_TAC[C_MEM_SING]];
    ASM_MESON_TAC[C_TG_TRANS;C_KPAIR_RIGHT_IN_DOUBLE_UNION]]);;
let SOURCE_SMALL_PIV = prove
 (`!S w A B f. SetTheory S /\ ~(w=0) /\ st_mem S f(st_tg S w) /\
   st_mem S f(st_piV S A B) /\ ~(f=st_pt S) ==>
   st_mem S A(st_tg S w) /\ !x. st_mem S x A ==> st_mem S(st_app S f x)(st_tg S w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`st_core S:V set_core`;`st_tg S w`;`A:V`;`B:V->V`;`f:V`] SOURCE_SMALL_PISET) THEN
  ASM_SIMP_TAC[GSYM SET_THEORY;GSYM st_mem;GSYM st_app;GSYM ST_PISET_CORE] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[SPINE_PIV_NONPT;C_TG_POS;SET_THEORY;st_tg];MESON_TAC[]]);;
let SOURCE_SMALL_PIV_APP = prove
 (`!S w A B f x. SetTheory S /\ source_smallAt S w f /\ st_mem S f(st_piV S A B) /\
   st_mem S x A ==> source_smallAt S w(st_app S f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `f=st_pt S` THENL
   [ASM_SIMP_TAC[ST_APP_PT;SOURCE_SMALL_PT];
    REWRITE_TAC[SOURCE_SMALL_AT] THEN ASM_MESON_TAC[SOURCE_SMALL_PIV;SOURCE_SMALL_AT]]);;
let SOURCE_PI_BOUND = new_definition
 `source_piBound S cval env phi w A bound rho =
   if source_smallAt S w(interp S cval env A phi rho)
   then c_sigmaPairs(st_core S)(interp S cval env A phi rho)(\x. bound(vpush x rho))
   else st_empty S`;;
let SOURCE_FIELD_SIZE_PI = prove
 (`!S cval env phi w r A bound. SetTheory S /\ source_constOn S cval env phi r A /\
   source_fieldSize S w(source_underBoth S cval env phi r A)bound ==>
   source_fieldSize S w r(source_piBound S cval env phi w A bound)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CONST_ON;SOURCE_FIELD_SIZE;SOURCE_SMALL_AT] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho0:num->V`] THEN DISCH_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_PI_BOUND] THEN COND_CASES_TAC THENL
   [REWRITE_TAC[st_mem;st_tg] THEN MATCH_MP_TAC C_TG_SIGMA_PAIRS_MEM THEN
    ASM_REWRITE_TAC[GSYM SET_THEORY;GSYM st_mem;GSYM st_tg] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[st_tg;C_TG_POS;GSYM SET_THEORY];ASM_MESON_TAC[SOURCE_SMALL_AT];
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL[`vpush x rho`;`vpush x rho0`]) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[SOURCE_UNDER_BOTH] THEN MAP_EVERY EXISTS_TAC[`x:V`;`rho:num->V`;`rho0:num->V`] THEN ASM_MESON_TAC[];
        ASM_REWRITE_TAC[]]];
    ASM_SIMP_TAC[ST_EMPTY_CORE;st_mem;st_tg;C_EMPTY_MEM_TG;GSYM SET_THEORY]]);;
let SOURCE_OCC_PRODUCT_SUPPORT = prove
 (`!S q rho A bounds bf gf.
   SetTheory S /\
   (!x. st_mem S x A ==> c_subset(st_core S)(bf x)(bounds x) /\
     (!j. st_mem S j(bf x) ==> source_occAdm(source_shiftOcc q)(gf x j) /\
       source_occHolds S(vpush x rho)(gf x j))) ==>
   c_subset(st_core S)(c_sigmaPairs(st_core S)A bf)(c_sigmaPairs(st_core S)A bounds) /\
   (!p. st_mem S p(c_sigmaPairs(st_core S)A bf) ==>
     source_occAdm q(source_occDown(gf(c_sfst(st_core S)p)(c_ssnd(st_core S)p))) /\
     source_occHolds S rho(source_occDown(gf(c_sfst(st_core S)p)(c_ssnd(st_core S)p)))) /\
   (!rho'. (!p. st_mem S p(c_sigmaPairs(st_core S)A bf) ==>
     source_occHolds S rho'(source_occDown(gf(c_sfst(st_core S)p)(c_ssnd(st_core S)p)))) ==>
     !x j. st_mem S x A /\ st_mem S j(bf x) ==> source_occHolds S(vpush x rho')(gf x j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[c_subset;GSYM st_mem] THEN X_GEN_TAC `p:V` THEN
    ASM_SIMP_TAC[st_mem;C_MEM_SIGMA_PAIRS;GSYM SET_THEORY] THEN ASM_MESON_TAC[c_subset;st_mem];
    X_GEN_TAC `p:V` THEN ASM_SIMP_TAC[st_mem;C_MEM_SIGMA_PAIRS;GSYM SET_THEORY] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:V`(X_CHOOSE_THEN `j:V` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[C_SFST_KPAIR;C_SSND_KPAIR;GSYM SET_THEORY] THEN
    SUBGOAL_THEN `source_occAdm(source_shiftOcc q)((gf:V->V->num#V list#V)x j) /\
      source_occHolds S(vpush x rho)(gf x j)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[st_mem];ALL_TAC] THEN
    MP_TAC(ISPECL[`q:num->num->bool`;`(gf:V->V->num#V list#V)x j`] SOURCE_OCC_SHIFT_DOWN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[GSYM SOURCE_OCC_PUSH_DOWN];
    X_GEN_TAC `rho':num->V` THEN DISCH_TAC THEN MAP_EVERY X_GEN_TAC[`x:V`;`j:V`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(FST((gf:V->V->num#V list#V)x j)=0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_OCC_SHIFT_DOWN];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_OCC_PUSH_DOWN] THEN
    SUBGOAL_THEN `st_mem S(c_kpair(st_core S)x j)(c_sigmaPairs(st_core S)A bf)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[st_mem;C_MEM_SIGMA_PAIRS;GSYM SET_THEORY] THEN
      MAP_EVERY EXISTS_TAC[`x:V`;`j:V`] THEN ASM_REWRITE_TAC[GSYM st_mem];ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c_kpair(st_core S)x j`) THEN
    ASM_SIMP_TAC[C_SFST_KPAIR;C_SSND_KPAIR;GSYM SET_THEORY]]);;
let SOURCE_FIELD_ACC_PI = prove
 (`!S cval env phi w q r A B bound. SetTheory S /\
   source_constOn S cval env phi r A /\
   source_fieldAcc S cval env phi w(source_shiftOcc q)(source_underBoth S cval env phi r A)bound B /\
   source_fibresTypedOn S cval env phi r A B /\
   (~(w=0) ==> source_fieldPt S cval env phi(source_underBoth S cval env phi r A)B) ==>
   source_fieldAcc S cval env phi w q r(source_piBound S cval env phi w A bound)(EForall A B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FIELD_ACC] THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho0:num->V`] THEN DISCH_TAC THEN X_GEN_TAC `f:V` THEN
  REWRITE_TAC[interp] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!rho':num->V. r rho rho' ==> interp S cval env A phi rho'=interp S cval env A phi rho` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONST_ON];ALL_TAC] THEN
  SUBGOAL_THEN `!x:V. st_mem S x(interp S cval env A phi rho) ==>
    st_IsTy S(interp S cval env B phi(vpush x rho))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FIBRES_TYPED_ON];ALL_TAC] THEN
  SUBGOAL_THEN `!rho' x. r rho rho' /\ st_mem S x(interp S cval env A phi rho) ==>
    st_IsTy S(interp S cval env B phi(vpush x rho'))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FIBRES_TYPED_ON];ALL_TAC] THEN
  ASM_CASES_TAC `source_smallAt S w(interp S cval env A phi rho)` THENL
   [SUBGOAL_THEN `?bf:V->V. ?gf:V->V->num#V list#V. !x. st_mem S x(interp S cval env A phi rho) ==>
      c_subset(st_core S)(bf x)(bound(vpush x rho)) /\
      (!j. st_mem S j(bf x) ==> source_occAdm(source_shiftOcc q)(gf x j) /\
        source_occHolds S(vpush x rho)(gf x j)) /\
      !s'. source_underBoth S cval env phi r A(vpush x rho)s' /\
        (!j. st_mem S j(bf x) ==> source_occHolds S s'(gf x j)) ==>
        st_mem S(st_app S f x)(interp S cval env B phi s')`
     (X_CHOOSE_THEN `bf:V->V`(X_CHOOSE_THEN `gf:V->V->num#V list#V` (LABEL_TAC "point_supports"))) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `x:V` THEN
      ASM_CASES_TAC `st_mem S x(interp S cval env A phi rho)` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `source_fieldAcc S cval env phi w(source_shiftOcc q)(source_underBoth S cval env phi r A)bound B` THEN
      REWRITE_TAC[SOURCE_FIELD_ACC] THEN
      DISCH_THEN(MP_TAC o SPECL[`vpush x rho`;`vpush x rho0`]) THEN
      ANTS_TAC THENL [REWRITE_TAC[SOURCE_UNDER_BOTH] THEN ASM_MESON_TAC[];ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `st_app S f x`) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_SMALL_PIV_APP;ST_APP_MEM_PIV_ALL];MESON_TAC[]];ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC[`c_sigmaPairs(st_core S)(interp S cval env A phi rho)bf`;
      `\p:V. source_occDown(gf(c_sfst(st_core S)p)(c_ssnd(st_core S)p))`] THEN
    MP_TAC(ISPECL[`S:st_ops`;`q:num->num->bool`;`rho:num->V`;`interp S cval env A phi rho`;
      `\x:V. (bound:(num->V)->V)(vpush x rho)`;`bf:V->V`;`gf:V->V->num#V list#V`] SOURCE_OCC_PRODUCT_SUPPORT) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(LABEL_TAC "product_transfer"))) THEN
    ASM_REWRITE_TAC[SOURCE_PI_BOUND] THEN
    X_GEN_TAC `rho':num->V` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(LABEL_TAC "all_product_holds")) THEN
    SUBGOAL_THEN `interp S cval env A phi rho'=interp S cval env A phi rho` SUBST1_TAC THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN
    MATCH_MP_TAC SOURCE_MEM_PIV_OF_APP THEN EXISTS_TAC `\x:V. interp S cval env B phi(vpush x rho)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    USE_THEN "point_supports" (fun th->MP_TAC(MATCH_MP(SPEC `x:V` th)
      (ASSUME `st_mem S x(interp S cval env A phi rho)`))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(LABEL_TAC "this_transfer"))) THEN
    USE_THEN "this_transfer" (MP_TAC o SPEC `vpush x rho'`) THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
       [REWRITE_TAC[SOURCE_UNDER_BOTH] THEN MAP_EVERY EXISTS_TAC[`x:V`;`rho:num->V`;`rho':num->V`] THEN ASM_SIMP_TAC[];
        X_GEN_TAC `j:V` THEN DISCH_TAC THEN
        USE_THEN "product_transfer" (fun th->USE_THEN "all_product_holds" (fun hs->
          MP_TAC(SPECL[`x:V`;`j:V`](MATCH_MP(SPEC `rho':num->V` th)hs)))) THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `~(w=0)` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_SMALL_AT];ALL_TAC] THEN
    SUBGOAL_THEN `f=st_pt S` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[SOURCE_SMALL_PIV;SOURCE_SMALL_AT];ALL_TAC] THEN
    SUBGOAL_THEN `source_fieldPt S cval env phi r(EForall A B)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_FIELD_PT_PI THEN ASM_SIMP_TAC[];ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC[`st_empty S`;`\j:V. (0,([]:V list),st_empty S)`] THEN
    ASM_SIMP_TAC[c_subset;GSYM st_mem;ST_NOT_MEM_EMPTY] THEN
    X_GEN_TAC `rho':num->V` THEN DISCH_TAC THEN
    UNDISCH_TAC `source_fieldPt S cval env phi r(EForall A B)` THEN
    REWRITE_TAC[SOURCE_FIELD_PT;interp] THEN DISCH_THEN(MP_TAC o SPECL[`rho:num->V`;`rho':num->V`]) THEN
    ASM_SIMP_TAC[]]);;
let source_recursive_products_theorems = [
 "SOURCE_SMALL_PISET",SOURCE_SMALL_PISET;
 "SOURCE_SMALL_PIV",SOURCE_SMALL_PIV;
 "SOURCE_SMALL_PIV_APP",SOURCE_SMALL_PIV_APP;
 "SOURCE_FIELD_SIZE_PI",SOURCE_FIELD_SIZE_PI;
 "SOURCE_OCC_PRODUCT_SUPPORT",SOURCE_OCC_PRODUCT_SUPPORT;
 "SOURCE_FIELD_ACC_PI",SOURCE_FIELD_ACC_PI];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE PRODUCTS VERIFIED] %s\n%!" name)source_recursive_products_theorems;;
