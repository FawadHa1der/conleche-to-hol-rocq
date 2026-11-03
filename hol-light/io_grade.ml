(* Infer-only hereditary claims for closed bound-variable readings. The
   source open-variable reading and operational callbacks are separate. *)
open Con_leche;;
open Spine_model;;
open Graded_context;;
open Graded_kernel;;
open Graded_eta;;
let GIOMem = new_definition
 `GIOMem S cval env phi ty rho v <=> GradedDenoted S cval env ty phi rho /\
   st_IsTy S (interp S cval env ty phi rho) /\ st_mem S v (interp S cval env ty phi rho)`;;
let GIOHered = new_recursive_definition expr_RECURSION
 `(!S cval env phi i rho v. GIOHered S cval env phi (EBVar i) rho v <=> F) /\
  (!S cval env phi i ty rho v. GIOHered S cval env phi (EFVar i ty) rho v <=> F) /\
  (!S cval env phi u rho v. GIOHered S cval env phi (ESort u) rho v <=> F) /\
  (!S cval env phi c us rho v. GIOHered S cval env phi (EConst c us) rho v <=> F) /\
  (!S cval env phi f a rho v. GIOHered S cval env phi (EApp f a) rho v <=> F) /\
  (!S cval env phi A b rho v. GIOHered S cval env phi (ELam A b) rho v <=> F) /\
  (!S cval env phi A B rho v. GIOHered S cval env phi (EForall A B) rho v <=>
    GradedDenoted S cval env A phi rho /\ st_IsTy S (interp S cval env A phi rho) /\
    (?cod. st_mem S v (st_piSet S (interp S cval env A phi rho) cod)) /\
    (?x. st_mem S x (interp S cval env A phi rho) /\ ~(st_app S v x = st_pt S)) /\
    (!x. st_mem S x (interp S cval env A phi rho) ==> st_app S v x = st_pt S \/
      GIOMem S cval env phi B (vpush x rho) (st_app S v x) \/
      GIOHered S cval env phi B (vpush x rho) (st_app S v x))) /\
  (!S cval env phi ty a b rho v. GIOHered S cval env phi (ELet ty a b) rho v <=> F) /\
  (!S cval env phi l rho v. GIOHered S cval env phi (ELit l) rho v <=> F) /\
  (!S cval env phi tn i sub rho v. GIOHered S cval env phi (EProj tn i sub) rho v <=> F)`;;
let GIORel = new_definition
 `GIORel S cval env phi ty rho v <=> v = st_pt S \/ GIOMem S cval env phi ty rho v \/ GIOHered S cval env phi ty rho v`;;
let () = Printf.printf "[IO GRADE] GIO_HERED_FORALL\n%!";;
let GIO_HERED_FORALL = prove
 (`!S cval env phi A B rho v. GIOHered S cval env phi (EForall A B) rho v <=>
   GradedDenoted S cval env A phi rho /\ st_IsTy S (interp S cval env A phi rho) /\
   (?cod. st_mem S v (st_piSet S (interp S cval env A phi rho) cod)) /\
   (?x. st_mem S x (interp S cval env A phi rho) /\ ~(st_app S v x = st_pt S)) /\
   (!x. st_mem S x (interp S cval env A phi rho) ==> GIORel S cval env phi B (vpush x rho) (st_app S v x))`,
  REWRITE_TAC[GIOHered; GIORel]);;
let () = Printf.printf "[IO GRADE] GIO_HERED_SHAPE\n%!";;
let GIO_HERED_SHAPE = prove
 (`!S cval env phi ty rho v. GIOHered S cval env phi ty rho v ==> ?A B. ty = EForall A B`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ty:kexpr` (cases "kexpr")) THEN
  REWRITE_TAC[GIOHered] THEN MESON_TAC[]);;
let () = Printf.printf "[IO GRADE] GIO_HERED_NE_POINT\n%!";;
let GIO_HERED_NE_POINT = prove
 (`!S cval env phi ty rho v. GIOHered S cval env phi ty rho v ==> ~(v = st_pt S)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `ty:kexpr`; `rho:num->V`; `v:V`] GIO_HERED_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `A:kexpr` (X_CHOOSE_THEN `B:kexpr` SUBST_ALL_TAC)) THEN
  UNDISCH_TAC `GIOHered S cval env phi (EForall A B) rho v` THEN REWRITE_TAC[GIOHered] THEN MESON_TAC[SPINE_APP_PT]);;
let () = Printf.printf "[IO GRADE] GIO_REL_NON_PI\n%!";;
let GIO_REL_NON_PI = prove
 (`!S cval env phi ty rho v. (!A B. ~(ty = EForall A B)) /\ GIORel S cval env phi ty rho v ==>
    v = st_pt S \/ GIOMem S cval env phi ty rho v`,
  REWRITE_TAC[GIORel] THEN MESON_TAC[GIO_HERED_SHAPE]);;
let () = Printf.printf "[IO GRADE] GIO_HERED_SLOT\n%!";;
let GIO_HERED_SLOT = prove
 (`!S cval env phi A B rho f a p D E. SetTheory S /\ GIOHered S cval env phi (EForall A B) rho f /\
    st_mem S f (st_piR S p D E) /\ st_mem S a D ==> GIORel S cval env phi B (vpush a rho) (st_app S f a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(f = st_pt S)` ASSUME_TAC THENL [ASM_MESON_TAC[GIO_HERED_NE_POINT]; ALL_TAC] THEN
  UNDISCH_TAC `GIOHered S cval env phi (EForall A B) rho f` THEN REWRITE_TAC[GIO_HERED_FORALL] THEN STRIP_TAC THEN
  ASM_CASES_TAC `p:bool` THENL
   [UNDISCH_TAC `st_mem S f (st_piR S p D E)` THEN ASM_SIMP_TAC[st_piR; ST_ITEV_TRUE; ST_MEM_TRUTHVAL];
    SUBGOAL_THEN `interp S cval env A phi rho = D` ASSUME_TAC THENL
     [MATCH_MP_TAC SPINE_PISET_DOMAIN THEN MAP_EVERY EXISTS_TAC [`S:st_ops`; `cod:V->V`; `E:V->V`; `f:V`] THEN
      ASM_SIMP_TAC[] THEN UNDISCH_TAC `st_mem S f (st_piR S p D E)` THEN ASM_SIMP_TAC[st_piR; ST_ITEV_FALSE];
      ASM_MESON_TAC[]]]);;
let () = Printf.printf "[IO GRADE] GIO_MEM_SLOT\n%!";;
let GIO_MEM_SLOT = prove
 (`!S cval env phi A B rho f a p D E. SetTheory S /\ GIOMem S cval env phi (EForall A B) rho f /\
    ~(f = st_pt S) /\ st_mem S f (st_piR S p D E) /\ st_mem S a D ==>
    GIOMem S cval env phi B (vpush a rho) (st_app S f a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GIOMem] THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S a (interp S cval env A phi rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC SPINE_SLOT_DOMAIN THEN MAP_EVERY EXISTS_TAC [`f:V`; `\x:V. interp S cval env B phi (vpush x rho)`] THEN
    ASM_REWRITE_TAC[GSYM(List.nth (CONJUNCTS interp) 6)] THEN MAP_EVERY EXISTS_TAC [`p:bool`; `D:V`; `E:V->V`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `GradedDenoted S cval env (EForall A B) phi rho` THEN REWRITE_TAC[GradedDenoted] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `interp S cval env A phi rho`;
    `\x:V. interp S cval env B phi (vpush x rho)`; `f:V`; `a:V`] ST_APP_MEM_PIV_ALL)) THEN
  ASM_REWRITE_TAC[GSYM(List.nth (CONJUNCTS interp) 6)]);;
let () = Printf.printf "[IO GRADE] GIO_REL_SLOT\n%!";;
let GIO_REL_SLOT = prove
 (`!S cval env phi A B rho f a p D E. SetTheory S /\ GIORel S cval env phi (EForall A B) rho f /\
    st_mem S f (st_piR S p D E) /\ st_mem S a D ==> GIORel S cval env phi B (vpush a rho) (st_app S f a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `f = st_pt S` THENL
   [ASM_REWRITE_TAC[GIORel; SPINE_APP_PT];
    UNDISCH_TAC `GIORel S cval env phi (EForall A B) rho f` THEN REWRITE_TAC[GIORel] THEN
    ASM_MESON_TAC[GIO_MEM_SLOT; GIO_HERED_SLOT; GIORel]]);;
let () = Printf.printf "[IO GRADE] GIO_LAM_REL\n%!";;
let GIO_LAM_REL = prove
 (`!S cval env phi A body cod rho. SetTheory S /\ GradedDenoted S cval env (ELam A body) phi rho /\
    (!x. st_mem S x (interp S cval env A phi rho) ==> GIORel S cval env phi cod (vpush x rho) (interp S cval env body phi (vpush x rho))) ==>
    GIORel S cval env phi (EForall A cod) rho (interp S cval env (ELam A body) phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `interp S cval env (ELam A body) phi rho = st_pt S` THENL
   [ASM_REWRITE_TAC[GIORel]; ALL_TAC] THEN
  REWRITE_TAC[GIORel] THEN DISJ2_TAC THEN DISJ2_TAC THEN REWRITE_TAC[GIO_HERED_FORALL] THEN
  UNDISCH_TAC `GradedDenoted S cval env (ELam A body) phi rho` THEN REWRITE_TAC[GradedDenoted] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `B:V->V` THEN MATCH_MP_TAC SPINE_PIV_NONPT THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[interp] THEN MATCH_MP_TAC ST_LAMV_MEM THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`S:st_ops`; `interp S cval env A phi rho`; `\x:V. interp S cval env body phi (vpush x rho)`] ST_LAMV_EXISTS_NONPT) THEN
    ASM_REWRITE_TAC[GSYM INTERP_LAM_EQ] THEN DISCH_THEN(X_CHOOSE_THEN `x:V` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:V` THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[interp] THEN ASM_SIMP_TAC[ST_APP_LAMV_ALL];
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN REWRITE_TAC[interp] THEN ASM_SIMP_TAC[ST_APP_LAMV_ALL]]);;
let GIO_MEM_RED = prove
 (`!S cval env Gamma phi ty ty' rho v. GRedSem S cval env Gamma ty ty' /\ GSat S cval env Gamma phi rho /\
    GIOMem S cval env phi ty rho v ==> GIOMem S cval env phi ty' rho v`,
  REWRITE_TAC[GRedSem; GIOMem] THEN MESON_TAC[ST_ISTY_NE_PT]);;
let GIO_REL_RED = prove
 (`!S cval env Gamma phi ty ty' rho v. GRedSem S cval env Gamma ty ty' /\ GSat S cval env Gamma phi rho /\
    (!A B. ty = EForall A B ==> ty' = ty) /\ GIORel S cval env phi ty rho v ==> GIORel S cval env phi ty' rho v`,
  REWRITE_TAC[GIORel] THEN MESON_TAC[GIO_MEM_RED; GIO_HERED_SHAPE]);;
let GIO_MEM_EXT = prove
 (`!S cval env phi ty rho rho' v. (!i. rho i = rho' i) ==> (GIOMem S cval env phi ty rho v <=> GIOMem S cval env phi ty rho' v)`,
  REWRITE_TAC[GSYM FUN_EQ_THM] THEN MESON_TAC[]);;
let GIO_HERED_EXT = prove
 (`!S cval env phi ty rho rho' v. (!i. rho i = rho' i) ==> (GIOHered S cval env phi ty rho v <=> GIOHered S cval env phi ty rho' v)`,
  REWRITE_TAC[GSYM FUN_EQ_THM] THEN MESON_TAC[]);;
let GIO_REL_EXT = prove
 (`!S cval env phi ty rho rho' v. (!i. rho i = rho' i) ==> (GIORel S cval env phi ty rho v <=> GIORel S cval env phi ty rho' v)`,
  REWRITE_TAC[GSYM FUN_EQ_THM] THEN MESON_TAC[]);;
let GIO_MEM_INST = prove
 (`!ty S cval env phi a k rho v. GradedDenoted S cval env a phi (shiftE k 0 rho) ==>
    (GIOMem S cval env phi (inst ty a k) rho v <=>
     GIOMem S cval env phi ty (instE (interp S cval env a phi (shiftE k 0 rho)) k rho) v)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GIOMem] THEN ASM_SIMP_TAC[GRADED_INST; INTERP_INST]);;
let () = Printf.printf "[IO GRADE] GIO_HERED_INST\n%!";;
let GIO_HERED_INST = prove
 (`!ty S cval env phi a k rho v. GradedDenoted S cval env a phi (shiftE k 0 rho) ==>
    GIOHered S cval env phi ty (instE (interp S cval env a phi (shiftE k 0 rho)) k rho) v ==>
    GIOHered S cval env phi (inst ty a k) rho v`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[GIOHered] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[inst; GIOHered] THEN
  ASM_SIMP_TAC[GRADED_INST; INTERP_INST; GIO_MEM_INST; SHIFTE_SUCC_PUSH_FUN; GSYM VPUSH_INSTE_FUN] THEN
  ASM_MESON_TAC[SHIFTE_SUCC_PUSH_FUN; VPUSH_INSTE_FUN]);;
let GIO_REL_INST = prove
 (`!ty S cval env phi a k rho v. GradedDenoted S cval env a phi (shiftE k 0 rho) /\
    GIORel S cval env phi ty (instE (interp S cval env a phi (shiftE k 0 rho)) k rho) v ==>
    GIORel S cval env phi (inst ty a k) rho v`,
  REWRITE_TAC[GIORel] THEN MESON_TAC[GIO_MEM_INST; GIO_HERED_INST]);;
let GIO_REL_INST0 = prove
 (`!ty S cval env phi a rho v. GradedDenoted S cval env a phi rho /\
    GIORel S cval env phi ty (vpush (interp S cval env a phi rho) rho) v ==>
    GIORel S cval env phi (inst0 ty a) rho v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[inst0] THEN MATCH_MP_TAC GIO_REL_INST THEN
  ASM_REWRITE_TAC[SHIFTE_ZERO_FUN; INSTE_ZERO_FUN]);;
let GIO_APP_REL = prove
 (`!S cval env phi A B f a rho. SetTheory S /\ GradedDenoted S cval env (EApp f a) phi rho /\
    GIORel S cval env phi (EForall A B) rho (interp S cval env f phi rho) ==>
    GIORel S cval env phi (inst0 B a) rho (interp S cval env (EApp f a) phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `GradedDenoted S cval env (EApp f a) phi rho` THEN REWRITE_TAC[GradedDenoted] THEN STRIP_TAC THEN
  REWRITE_TAC[interp] THEN MATCH_MP_TAC GIO_REL_INST0 THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GIO_REL_SLOT THEN MAP_EVERY EXISTS_TAC [`A:kexpr`; `p:bool`; `A':V`; `B':V->V`] THEN ASM_REWRITE_TAC[]);;
let GIO_MEM_INST0 = prove
 (`!ty S cval env phi a rho v. GradedDenoted S cval env a phi rho ==>
    (GIOMem S cval env phi (inst0 ty a) rho v <=>
     GIOMem S cval env phi ty (vpush (interp S cval env a phi rho) rho) v)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GIOMem; INTERP_INST0] THEN ASM_SIMP_TAC[GRADED_INST0]);;
let GIO_APP_MEMBER_OR_POINT = prove
 (`!S cval env phi A B f a rho. SetTheory S /\ GradedDenoted S cval env (EApp f a) phi rho /\
    (interp S cval env f phi rho = st_pt S \/ GIOMem S cval env phi (EForall A B) rho (interp S cval env f phi rho)) ==>
    interp S cval env (EApp f a) phi rho = st_pt S \/
    GIOMem S cval env phi (inst0 B a) rho (interp S cval env (EApp f a) phi rho)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN ASM_CASES_TAC `interp S cval env f phi rho = st_pt S` THENL
   [ASM_REWRITE_TAC[interp; SPINE_APP_PT]; ALL_TAC] THEN
  SUBGOAL_THEN `GIOMem S cval env phi (EForall A B) rho (interp S cval env f phi rho)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `GradedDenoted S cval env (EApp f a) phi rho` THEN REWRITE_TAC[GradedDenoted] THEN STRIP_TAC THEN
  DISJ2_TAC THEN ASM_SIMP_TAC[GIO_MEM_INST0; interp] THEN
  MATCH_MP_TAC GIO_MEM_SLOT THEN MAP_EVERY EXISTS_TAC [`A:kexpr`; `p:bool`; `A':V`; `B':V->V`] THEN ASM_REWRITE_TAC[]);;

let io_grade_theorems = [
  "GIO_MEM_INST0",GIO_MEM_INST0;
  "GIO_REL_INST0",GIO_REL_INST0;
  "GIO_HERED_FORALL",GIO_HERED_FORALL;
  "GIO_HERED_SHAPE",GIO_HERED_SHAPE;
  "GIO_HERED_NE_POINT",GIO_HERED_NE_POINT;
  "GIO_REL_NON_PI",GIO_REL_NON_PI;
  "GIO_HERED_SLOT",GIO_HERED_SLOT;
  "GIO_MEM_SLOT",GIO_MEM_SLOT;
  "GIO_REL_SLOT",GIO_REL_SLOT;
  "GIO_LAM_REL",GIO_LAM_REL;
  "GIO_MEM_RED",GIO_MEM_RED;
  "GIO_REL_RED",GIO_REL_RED;
  "GIO_MEM_EXT",GIO_MEM_EXT;
  "GIO_HERED_EXT",GIO_HERED_EXT;
  "GIO_REL_EXT",GIO_REL_EXT;
  "GIO_MEM_INST",GIO_MEM_INST;
  "GIO_HERED_INST",GIO_HERED_INST;
  "GIO_REL_INST",GIO_REL_INST;
  "GIO_APP_REL",GIO_APP_REL;
  "GIO_APP_MEMBER_OR_POINT",GIO_APP_MEMBER_OR_POINT;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[IO GRADE VERIFIED] %s\n%!" name) io_grade_theorems;;
