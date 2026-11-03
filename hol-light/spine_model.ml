(* Graded spines and telescope fits for constructor-directed iota.
   These are semantic premises, never runtime typing checks.
   GRedSem/GInferSem are the source-style graded judgments. The legacy
   checker still needs its soundness proof migrated before it can use them. *)
open Con_leche;;
open Set_theory_core;;
let spine_apps = new_recursive_definition list_RECURSION
 `(!S f. spine_apps S f [] = f) /\
  (!S f a xs. spine_apps S f (CONS a xs) = spine_apps S (st_app S f a) xs)`;;
let spine_slots = new_recursive_definition list_RECURSION
 `(!S f. spine_slots S f [] <=> T) /\
  (!S f a xs. spine_slots S f (CONS a xs) <=>
    (?p A B. st_mem S f (st_piR S p A B) /\ st_mem S a A /\
      (p ==> !x. st_mem S x A ==> st_mem S (B x) (st_univ S 0)) /\
      (~p ==> st_IsTy S A)) /\ spine_slots S (st_app S f a) xs)`;;
let SPINE_APP_PT = prove
 (`!S x. st_app S (st_pt S) x = st_pt S`,REWRITE_TAC[st_app; st_pt; C_APP_PT]);;
let SPINE_APPS_PT = prove
 (`!xs S. spine_apps S (st_pt S) xs = st_pt S`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[spine_apps; SPINE_APP_PT]);;
let SPINE_APPS_NE_PT = prove
 (`!S f xs. ~(spine_apps S f xs = st_pt S) ==> ~(f = st_pt S)`,
  MESON_TAC[SPINE_APPS_PT]);;
let SPINE_APPS_APPEND = prove
 (`!xs ys S f. spine_apps S f (APPEND xs ys) = spine_apps S (spine_apps S f xs) ys`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; spine_apps]);;
let SPINE_INTERP_APPS = prove
 (`!xs S cval env phi rho f. interp S cval env (mkAppN f xs) phi rho =
    spine_apps S (interp S cval env f phi rho) (MAP (\e. interp S cval env e phi rho) xs)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[mkAppN; MAP; spine_apps; interp]);;
let () = Printf.printf "[SPINE MODEL] SPINE_PISET_DOMAIN\n%!";;
let SPINE_PISET_DOMAIN = prove
 (`!S A B A' B' f. SetTheory S /\ st_mem S f (st_piSet S A B) /\ st_mem S f (st_piSet S A' B') ==> A = A'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`st_core S`; `A:V`; `B:V->V`; `A':V`; `B':V->V`; `f:V`] C_PISET_DOM_UNIQUE) THEN
  ASM_SIMP_TAC[GSYM SET_THEORY; GSYM ST_PISET_CORE; GSYM st_mem]);;
let SPINE_PIV_NONPT = prove
 (`!S A B f. SetTheory S /\ st_mem S f (st_piV S A B) /\ ~(f = st_pt S)
    ==> st_mem S f (st_piSet S A B)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `!x. st_mem S x A ==> st_mem S ((B:V->V) x) (st_univ S 0)` THENL
   [UNDISCH_TAC `st_mem S f (st_piV S A B)` THEN ASM_SIMP_TAC[ST_PIV_TRUE; ST_MEM_TRUTHVAL];
    UNDISCH_TAC `st_mem S f (st_piV S A B)` THEN ASM_SIMP_TAC[ST_PIV_FALSE]]);;
let () = Printf.printf "[SPINE MODEL] SPINE_SLOT_DOMAIN\n%!";;
let SPINE_SLOT_DOMAIN = prove
 (`!S f a A B. SetTheory S /\ st_mem S f (st_piV S A B) /\ ~(f = st_pt S) /\
    (?p A' B'. st_mem S f (st_piR S p A' B') /\ st_mem S a A') ==> st_mem S a A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S f (st_piSet S A B)` ASSUME_TAC THENL
   [MATCH_MP_TAC SPINE_PIV_NONPT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `p:bool` THENL
   [UNDISCH_TAC `st_mem S f (st_piR S p A' B')` THEN ASM_SIMP_TAC[st_piR; ST_ITEV_TRUE; ST_MEM_TRUTHVAL];
    SUBGOAL_THEN `A:V = A'` SUBST1_TAC THENL
     [MATCH_MP_TAC SPINE_PISET_DOMAIN THEN MAP_EVERY EXISTS_TAC [`S:st_ops`; `B:V->V`; `B':V->V`; `f:V`] THEN
      ASM_SIMP_TAC[] THEN UNDISCH_TAC `st_mem S f (st_piR S p A' B')` THEN ASM_SIMP_TAC[st_piR; ST_ITEV_FALSE];
      ASM_REWRITE_TAC[]]]);;
let () = Printf.printf "[SPINE MODEL] SPINE_SLOTS_TYPED_CONS\n%!";;
let SPINE_SLOTS_TYPED_CONS = prove
 (`!S f a xs A B. SetTheory S /\ spine_slots S f (CONS a xs) /\
    ~(spine_apps S f (CONS a xs) = st_pt S) /\ st_mem S f (st_piV S A B)
    ==> st_mem S a A /\ spine_slots S (st_app S f a) xs /\
      st_mem S (st_app S f a) (B a) /\ ~(spine_apps S (st_app S f a) xs = st_pt S)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[spine_slots; spine_apps] THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S a A` ASSUME_TAC THENL
   [MATCH_MP_TAC SPINE_SLOT_DOMAIN THEN MAP_EVERY EXISTS_TAC [`f:V`; `B:V->V`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[SPINE_APPS_NE_PT; spine_apps; SPINE_APPS_PT; ST_APP_PT]; ASM_MESON_TAC[]]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (ISPECL [`S:st_ops`; `A:V`; `B:V->V`; `f:V`; `a:V`] ST_APP_MEM_PIV_ALL) THEN ASM_REWRITE_TAC[]);;
let SPINE_SLOTS_CONS_PIV = prove
 (`!S f a xs A B. st_mem S f (st_piV S A B) /\ st_mem S a A /\ st_IsTy S A /\
    spine_slots S (st_app S f a) xs ==> spine_slots S f (CONS a xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[spine_slots] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`!x. st_mem S x A ==> st_mem S ((B:V->V) x) (st_univ S 0)`; `A:V`; `B:V->V`] THEN
  ASM_REWRITE_TAC[GSYM st_piV]);;

(* Source-style grading. In particular applications retain both the domain
   witness and the Prop/non-Prop side conditions; abstractions have typed
   fibres. The old structural WellDenoted remains a proved consequence. *)
let GradedDenoted = new_recursive_definition expr_RECURSION
 `(!S cval env i phi rho. GradedDenoted S cval env (EBVar i) phi rho <=> T) /\
  (!S cval env i ty phi rho. GradedDenoted S cval env (EFVar i ty) phi rho <=> F) /\
  (!S cval env u phi rho. GradedDenoted S cval env (ESort u) phi rho <=> T) /\
  (!S cval env c us phi rho. GradedDenoted S cval env (EConst c us) phi rho <=>
    ?ci. Env_find env c = SOME ci /\ LENGTH us = LENGTH (cv_lparams (toConstantVal ci))) /\
  (!S cval env f a phi rho. GradedDenoted S cval env (EApp f a) phi rho <=>
    GradedDenoted S cval env f phi rho /\ GradedDenoted S cval env a phi rho /\
    ?p A B. st_mem S (interp S cval env f phi rho) (st_piR S p A B) /\
      st_mem S (interp S cval env a phi rho) A /\
      (p ==> !x. st_mem S x A ==> st_mem S (B x) (st_univ S 0)) /\ (~p ==> st_IsTy S A)) /\
  (!S cval env A b phi rho. GradedDenoted S cval env (ELam A b) phi rho <=>
    GradedDenoted S cval env A phi rho /\ st_IsTy S (interp S cval env A phi rho) /\
    (!x. st_mem S x (interp S cval env A phi rho) ==> GradedDenoted S cval env b phi (vpush x rho)) /\
    ?B. (!x. st_mem S x (interp S cval env A phi rho) ==> st_mem S (interp S cval env b phi (vpush x rho)) (B x)) /\
      (!x. st_mem S x (interp S cval env A phi rho) ==> st_IsTy S (B x))) /\
  (!S cval env A B phi rho. GradedDenoted S cval env (EForall A B) phi rho <=>
    GradedDenoted S cval env A phi rho /\ st_IsTy S (interp S cval env A phi rho) /\
    (!x. st_mem S x (interp S cval env A phi rho) ==> GradedDenoted S cval env B phi (vpush x rho)) /\
    (!x. st_mem S x (interp S cval env A phi rho) ==> st_IsTy S (interp S cval env B phi (vpush x rho)))) /\
  (!S cval env ty v b phi rho. GradedDenoted S cval env (ELet ty v b) phi rho <=>
    GradedDenoted S cval env v phi rho /\ GradedDenoted S cval env b phi (vpush (interp S cval env v phi rho) rho)) /\
  (!S cval env l phi rho. GradedDenoted S cval env (ELit l) phi rho <=> WellDenoted_lit env l) /\
  (!S cval env tn i sub phi rho. GradedDenoted S cval env (EProj tn i sub) phi rho <=>
    (?entry. Env_findProj env tn i = SOME entry) /\ GradedDenoted S cval env sub phi rho)`;;
let GRADED_STRUCTURAL = prove
 (`!e S cval env phi rho. GradedDenoted S cval env e phi rho ==> WellDenoted S cval env e phi rho`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[GradedDenoted; WellDenoted] THEN SIMP_TAC[]);;
let GSat = new_recursive_definition list_RECURSION
 `(!S cval env phi rho. GSat S cval env [] phi rho <=> T) /\
  (!S cval env A Gamma phi rho. GSat S cval env (CONS A Gamma) phi rho <=>
    GSat S cval env Gamma phi (shiftE 1 0 rho) /\
    GradedDenoted S cval env A phi (shiftE 1 0 rho) /\
    st_IsTy S (interp S cval env A phi (shiftE 1 0 rho)) /\
    st_mem S (rho 0) (interp S cval env A phi (shiftE 1 0 rho)))`;;
let GSAT_STRUCTURAL = prove
 (`!Gamma S cval env phi rho. GSat S cval env Gamma phi rho ==> Sat S cval env Gamma phi rho`,
  LIST_INDUCT_TAC THEN ASM_SIMP_TAC[GSat; SAT_DEF; GRADED_STRUCTURAL]);;
let GRedSem = new_definition
 `GRedSem S cval env Gamma e e' <=> !phi rho.
    GSat S cval env Gamma phi rho /\ GradedDenoted S cval env e phi rho /\
    ~(interp S cval env e phi rho = st_pt S)
    ==> GradedDenoted S cval env e' phi rho /\ interp S cval env e phi rho = interp S cval env e' phi rho`;;
let GDefEqSem = new_definition
 `GDefEqSem S cval env Gamma a b <=> !phi rho.
    GSat S cval env Gamma phi rho /\ GradedDenoted S cval env a phi rho /\ GradedDenoted S cval env b phi rho /\
    ~(interp S cval env a phi rho = st_pt S) /\ ~(interp S cval env b phi rho = st_pt S)
    ==> interp S cval env a phi rho = interp S cval env b phi rho`;;
let GInferSem = new_definition
 `GInferSem S cval env Gamma e ty <=> !phi rho. GSat S cval env Gamma phi rho
    ==> GradedDenoted S cval env e phi rho /\ GradedDenoted S cval env ty phi rho /\
      st_IsTy S (interp S cval env ty phi rho) /\ st_mem S (interp S cval env e phi rho) (interp S cval env ty phi rho)`;;
let GRADED_APP_TYPED = prove
 (`!S cval env phi rho f a A B. GradedDenoted S cval env f phi rho /\
    GradedDenoted S cval env a phi rho /\ st_mem S (interp S cval env f phi rho) (st_piV S A B) /\
    st_mem S (interp S cval env a phi rho) A /\ st_IsTy S A
    ==> GradedDenoted S cval env (EApp f a) phi rho`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GradedDenoted] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`!x. st_mem S x A ==> st_mem S ((B:V->V) x) (st_univ S 0)`; `A:V`; `B:V->V`] THEN
  ASM_REWRITE_TAC[GSYM st_piV]);;
let () = Printf.printf "[SPINE MODEL] GRADED_SPINE_INV\n%!";;
let GRADED_SPINE_INV = prove
 (`!xs S cval env phi rho f. GradedDenoted S cval env (mkAppN f xs) phi rho
    ==> GradedDenoted S cval env f phi rho /\ ALL (\e. GradedDenoted S cval env e phi rho) xs /\
      spine_slots S (interp S cval env f phi rho) (MAP (\e. interp S cval env e phi rho) xs)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[mkAppN; ALL; MAP; spine_slots];
    REPEAT GEN_TAC THEN REWRITE_TAC[mkAppN] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
      `phi:kname->num`; `rho:num->V`; `EApp f h`]) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GradedDenoted; ALL; MAP; spine_slots; interp] THEN MESON_TAC[]]);;
let () = Printf.printf "[SPINE MODEL] GRADED_SPINE_OF_SLOTS\n%!";;
let GRADED_SPINE_OF_SLOTS = prove
 (`!xs S cval env phi rho f. GradedDenoted S cval env f phi rho /\
    ALL (\e. GradedDenoted S cval env e phi rho) xs /\
    spine_slots S (interp S cval env f phi rho) (MAP (\e. interp S cval env e phi rho) xs)
    ==> GradedDenoted S cval env (mkAppN f xs) phi rho`,
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[mkAppN];
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL; MAP; spine_slots; mkAppN] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[GradedDenoted; interp] THEN ASM_MESON_TAC[]]);;
let teleFit_RULES,teleFit_INDUCT,teleFit_CASES = new_inductive_definition
 `(!S cval env phi rho ty. teleFit S cval env phi rho ty [] (interp S cval env ty phi rho)) /\
  (!S cval env phi rho A B a xs rest. st_mem S a (interp S cval env A phi rho) /\
    teleFit S cval env phi (vpush a rho) B xs rest
    ==> teleFit S cval env phi rho (EForall A B) (CONS a xs) rest)`;;
let TELEFIT_NIL_INV = prove
 (`!S cval env phi rho ty rest. teleFit S cval env phi rho ty [] rest
    ==> rest = interp S cval env ty phi rho`,
  ONCE_REWRITE_TAC[teleFit_CASES] THEN REWRITE_TAC[distinctness "list"] THEN MESON_TAC[]);;
let TELEFIT_CONS_INV = prove
 (`!S cval env phi rho ty a xs rest. teleFit S cval env phi rho ty (CONS a xs) rest
    ==> ?A B. ty = EForall A B /\ st_mem S a (interp S cval env A phi rho) /\
      teleFit S cval env phi (vpush a rho) B xs rest`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [teleFit_CASES] THEN
  REWRITE_TAC[distinctness "list"; injectivity "list"; UNWIND_THM1; UNWIND_THM2] THEN MESON_TAC[]);;
let () = Printf.printf "[SPINE MODEL] GRADED_INSTL\n%!";;
let GRADED_INSTL = prove
 (`!e S cval env phi ks ls rho.
    GradedDenoted S cval env (instL ks ls e) phi rho <=>
    GradedDenoted S cval env e (Level_substFn phi ks ls) rho`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[instL; GradedDenoted; INTERP_INSTL; LENGTH_MAP] THEN ASM_REWRITE_TAC[]);;
let () = Printf.printf "[SPINE MODEL] SPINE_SLOTS_OF_FIT\n%!";;
let SPINE_SLOTS_OF_FIT = prove
 (`!xs S cval env phi rho ty rest f.
    teleFit S cval env phi rho ty xs rest /\ GradedDenoted S cval env ty phi rho /\
    st_mem S f (interp S cval env ty phi rho) /\ SetTheory S
    ==> spine_slots S f xs /\ st_mem S (spine_apps S f xs) rest`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[spine_slots; spine_apps] THEN MESON_TAC[TELEFIT_NIL_INV];
    POP_ASSUM(LABEL_TAC "ih") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`;
      `rho:num->V`; `ty:kexpr`; `h:V`; `t:V list`; `rest:V`] TELEFIT_CONS_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `A:kexpr` (X_CHOOSE_THEN `B:kexpr` STRIP_ASSUME_TAC)) THEN
    SUBST_ALL_TAC(ASSUME `ty = EForall A B`) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GradedDenoted; interp]) THEN
    SUBGOAL_THEN `st_mem S (st_app S f h) (interp S cval env B phi (vpush h rho))` ASSUME_TAC THENL
     [MATCH_MP_TAC (BETA_RULE(ISPECL [`S:st_ops`; `interp S cval env A phi rho`;
       `\x:V. interp S cval env B phi (vpush x rho)`; `f:V`; `h:V`] ST_APP_MEM_PIV_ALL)) THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "ih" (MP_TAC o ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
      `phi:kname->num`; `vpush h (rho:num->V)`; `B:kexpr`; `rest:V`; `st_app S f h`]) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[spine_apps] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SPINE_SLOTS_CONS_PIV THEN
    MAP_EVERY EXISTS_TAC [`interp S cval env A phi rho`; `\x:V. interp S cval env B phi (vpush x rho)`] THEN
    ASM_SIMP_TAC[]]);;
let GRADED_OF_FIT = prove
 (`!S cval env phi rho rhoT ty rest f xs. SetTheory S /\
    teleFit S cval env phi rhoT ty (MAP (\e. interp S cval env e phi rho) xs) rest /\
    GradedDenoted S cval env ty phi rhoT /\ GradedDenoted S cval env f phi rho /\
    st_mem S (interp S cval env f phi rho) (interp S cval env ty phi rhoT) /\
    ALL (\e. GradedDenoted S cval env e phi rho) xs
    ==> GradedDenoted S cval env (mkAppN f xs) phi rho /\
      st_mem S (interp S cval env (mkAppN f xs) phi rho) rest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`MAP (\e. interp S cval env e phi rho) xs`; `S:st_ops`;
    `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rhoT:num->V`;
    `ty:kexpr`; `rest:V`; `interp S cval env f phi rho`] SPINE_SLOTS_OF_FIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[SPINE_INTERP_APPS] THEN
  MATCH_MP_TAC GRADED_SPINE_OF_SLOTS THEN ASM_REWRITE_TAC[]);;
let () = Printf.printf "[SPINE MODEL] SPINE_SLOTS_FOUR\n%!";;
let SPINE_SLOTS_FOUR = prove
 (`!S f a b c d A B D E R. SetTheory S /\ spine_slots S f [a;b;c;d] /\
    ~(spine_apps S f [a;b;c;d] = st_pt S) /\
    st_mem S f (st_piV S A (\a. st_piV S (B a) (\b. st_piV S (D a b)
      (\c. st_piV S (E a b c) (R a b c)))))
    ==> st_mem S a A /\ st_mem S b (B a) /\ st_mem S c (D a b) /\ st_mem S d (E a b c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (BETA_RULE(ISPECL [`S:st_ops`; `f:V`; `a:V`; `[b:V;c;d]`; `A:V`;
    `\a:V. st_piV S (B a) (\b:V. st_piV S (D a b) (\c:V. st_piV S (E a b c) (R a b c)))`] SPINE_SLOTS_TYPED_CONS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC (BETA_RULE(ISPECL [`S:st_ops`; `st_app S f a`; `b:V`; `[c:V;d]`; `(B:V->V) a`;
    `\b:V. st_piV S ((D:V->V->V) a b) (\c:V. st_piV S ((E:V->V->V->V) a b c) ((R:V->V->V->V->V) a b c))`] SPINE_SLOTS_TYPED_CONS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC (BETA_RULE(ISPECL [`S:st_ops`; `st_app S (st_app S f a) b`; `c:V`; `[d:V]`; `(D:V->V->V) a b`;
    `\c:V. st_piV S ((E:V->V->V->V) a b c) ((R:V->V->V->V->V) a b c)`] SPINE_SLOTS_TYPED_CONS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC (ISPECL [`S:st_ops`; `st_app S (st_app S (st_app S f a) b) c`; `d:V`; `[]:V list`;
    `(E:V->V->V->V) a b c`; `(R:V->V->V->V->V) a b c`] SPINE_SLOTS_TYPED_CONS) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let GRADED_LAM_TYPED = prove
 (`!S cval env phi rho A b B. GradedDenoted S cval env A phi rho /\
    st_IsTy S (interp S cval env A phi rho) /\
    (!x. st_mem S x (interp S cval env A phi rho) ==> GradedDenoted S cval env b phi (vpush x rho) /\
       st_mem S (interp S cval env b phi (vpush x rho)) (B x) /\ st_IsTy S (B x))
    ==> GradedDenoted S cval env (ELam A b) phi rho`,
  REWRITE_TAC[GradedDenoted] THEN MESON_TAC[]);;
let GRADED_FORALL_TYPED = prove
 (`!S cval env phi rho A B. GradedDenoted S cval env A phi rho /\
    st_IsTy S (interp S cval env A phi rho) /\
    (!x. st_mem S x (interp S cval env A phi rho) ==> GradedDenoted S cval env B phi (vpush x rho) /\
       st_IsTy S (interp S cval env B phi (vpush x rho)))
    ==> GradedDenoted S cval env (EForall A B) phi rho`,
  REWRITE_TAC[GradedDenoted] THEN MESON_TAC[]);;
let GRADED_LAM_MEM = prove
 (`!S cval env phi rho A b B. SetTheory S /\ GradedDenoted S cval env A phi rho /\
    st_IsTy S (interp S cval env A phi rho) /\
    (!x. st_mem S x (interp S cval env A phi rho) ==> GradedDenoted S cval env b phi (vpush x rho) /\
       st_mem S (interp S cval env b phi (vpush x rho)) (B x) /\ st_IsTy S (B x))
    ==> GradedDenoted S cval env (ELam A b) phi rho /\
      st_mem S (interp S cval env (ELam A b) phi rho) (st_piV S (interp S cval env A phi rho) B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC GRADED_LAM_TYPED THEN EXISTS_TAC `B:V->V` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[interp] THEN MATCH_MP_TAC ST_LAMV_MEM THEN ASM_MESON_TAC[]]);;
let GRADED_LAM_MEM_AS = prove
 (`!S cval env phi rho A b A0 B. SetTheory S /\ interp S cval env A phi rho = A0 /\
    GradedDenoted S cval env A phi rho /\ st_IsTy S A0 /\
    (!x. st_mem S x A0 ==> GradedDenoted S cval env b phi (vpush x rho) /\
       st_mem S (interp S cval env b phi (vpush x rho)) (B x) /\ st_IsTy S (B x))
    ==> GradedDenoted S cval env (ELam A b) phi rho /\
      st_mem S (interp S cval env (ELam A b) phi rho) (st_piV S A0 B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`;
    `rho:num->V`; `A:kexpr`; `b:kexpr`; `B:V->V`] GRADED_LAM_MEM) THEN ASM_REWRITE_TAC[]);;
let GRADED_APP_MEM = prove
 (`!S cval env phi rho f a A B. SetTheory S /\ GradedDenoted S cval env f phi rho /\
    GradedDenoted S cval env a phi rho /\ st_mem S (interp S cval env f phi rho) (st_piV S A B) /\
    st_mem S (interp S cval env a phi rho) A /\ st_IsTy S A
    ==> GradedDenoted S cval env (EApp f a) phi rho /\
      st_mem S (interp S cval env (EApp f a) phi rho) (B (interp S cval env a phi rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC GRADED_APP_TYPED THEN MAP_EVERY EXISTS_TAC [`A:V`; `B:V->V`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[interp] THEN MATCH_MP_TAC (ISPECL [`S:st_ops`; `A:V`; `B:V->V`;
      `interp S cval env f phi rho`; `interp S cval env a phi rho`] ST_APP_MEM_PIV_ALL) THEN ASM_REWRITE_TAC[]]);;
let SPINE_SLOTS_APPEND = prove
 (`!xs ys S f. spine_slots S f (APPEND xs ys) <=> spine_slots S f xs /\ spine_slots S (spine_apps S f xs) ys`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; spine_slots; spine_apps] THEN MESON_TAC[]);;
let SPINE_SLOTS_SINGLE = prove
 (`!S f a A B. SetTheory S /\ st_mem S f (st_piV S A B) /\ st_mem S a A /\ st_IsTy S A
    ==> spine_slots S f [a] /\ st_mem S (st_app S f a) (B a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SPINE_SLOTS_CONS_PIV THEN MAP_EVERY EXISTS_TAC [`A:V`; `B:V->V`] THEN ASM_REWRITE_TAC[spine_slots];
    MATCH_MP_TAC(ISPECL [`S:st_ops`; `A:V`; `B:V->V`; `f:V`; `a:V`] ST_APP_MEM_PIV_ALL) THEN ASM_REWRITE_TAC[]]);;
let () = Printf.printf "[SPINE MODEL] SPINE_SLOTS_THREE_TYPED\n%!";;
let SPINE_SLOTS_THREE_TYPED = prove
 (`!S f a b c A B D R. SetTheory S /\
    st_mem S f (st_piV S A (\a. st_piV S (B a) (\b. st_piV S (D a b) (R a b)))) /\
    st_mem S a A /\ st_IsTy S A /\ st_mem S b (B a) /\ st_IsTy S (B a) /\
    st_mem S c (D a b) /\ st_IsTy S (D a b)
    ==> spine_slots S f [a;b;c] /\ st_mem S (spine_apps S f [a;b;c]) (R a b c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `f:V`; `a:V`; `A:V`;
    `\a:V. st_piV S (B a) (\b:V. st_piV S (D a b) (R a b))`] SPINE_SLOTS_SINGLE)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `st_app S f a`; `b:V`; `(B:V->V) a`;
    `\b:V. st_piV S ((D:V->V->V) a b) ((R:V->V->V->V) a b)`] SPINE_SLOTS_SINGLE)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `st_app S (st_app S f a) b`; `c:V`; `(D:V->V->V) a b`;
    `(R:V->V->V->V) a b`] SPINE_SLOTS_SINGLE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[spine_apps] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`[a:V]`; `[b:V;c]`; `S:st_ops`; `f:V`] SPINE_SLOTS_APPEND) THEN
  MP_TAC(ISPECL [`[b:V]`; `[c:V]`; `S:st_ops`; `st_app S f a`] SPINE_SLOTS_APPEND) THEN
  ASM_REWRITE_TAC[APPEND; spine_apps] THEN MESON_TAC[]);;
let SPINE_SLOTS_FOUR_TYPED = prove
 (`!S f a b c d A B D E R. SetTheory S /\
    st_mem S f (st_piV S A (\a. st_piV S (B a) (\b. st_piV S (D a b) (\c. st_piV S (E a b c) (R a b c))))) /\
    st_mem S a A /\ st_IsTy S A /\ st_mem S b (B a) /\ st_IsTy S (B a) /\
    st_mem S c (D a b) /\ st_IsTy S (D a b) /\ st_mem S d (E a b c) /\ st_IsTy S (E a b c)
    ==> spine_slots S f [a;b;c;d] /\ st_mem S (spine_apps S f [a;b;c;d]) (R a b c d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `f:V`; `a:V`; `b:V`; `c:V`; `A:V`; `B:V->V`; `D:V->V->V`;
    `\a:V. \b:V. \c:V. st_piV S (E a b c) (R a b c)`] SPINE_SLOTS_THREE_TYPED)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `spine_apps S f [a;b;c]`; `d:V`; `(E:V->V->V->V) a b c`;
    `(R:V->V->V->V->V) a b c`] SPINE_SLOTS_SINGLE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[spine_apps]) THEN
  MP_TAC(ISPECL [`[a:V;b;c]`; `[d:V]`; `S:st_ops`; `f:V`] SPINE_SLOTS_APPEND) THEN
  ASM_REWRITE_TAC[APPEND; spine_apps]);;
let spine_model_theorems = [
  "SPINE_SLOT_DOMAIN",SPINE_SLOT_DOMAIN; "SPINE_SLOTS_TYPED_CONS",SPINE_SLOTS_TYPED_CONS;
  "SPINE_INTERP_APPS",SPINE_INTERP_APPS; "SPINE_SLOTS_APPEND",SPINE_SLOTS_APPEND;
  "GRADED_STRUCTURAL",GRADED_STRUCTURAL; "GSAT_STRUCTURAL",GSAT_STRUCTURAL; "GRADED_INSTL",GRADED_INSTL;
  "GRADED_SPINE_INV",GRADED_SPINE_INV; "GRADED_SPINE_OF_SLOTS",GRADED_SPINE_OF_SLOTS;
  "SPINE_SLOTS_OF_FIT",SPINE_SLOTS_OF_FIT; "GRADED_OF_FIT",GRADED_OF_FIT;
  "SPINE_SLOTS_FOUR",SPINE_SLOTS_FOUR; "SPINE_SLOTS_THREE_TYPED",SPINE_SLOTS_THREE_TYPED;
  "SPINE_SLOTS_FOUR_TYPED",SPINE_SLOTS_FOUR_TYPED;
  "GRADED_LAM_MEM",GRADED_LAM_MEM; "GRADED_APP_MEM",GRADED_APP_MEM
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SPINE VERIFIED] %s\n%!" name) spine_model_theorems;;
