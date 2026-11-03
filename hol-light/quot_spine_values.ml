(* Domains of actual quotient values are recovered from graded application
   slots at non-point redexes. The strict branch adds no runtime certificate. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_quotient;;
open Set_model_quot;;
open Spine_model;;
open Quot_rule_values;;
let QUOT_LIFT_VALUE_MEM = prove
 (`!S u v. SetTheory S ==> st_mem S (c_quotLiftV (st_core S) u v)
    (st_piV S (st_typeU S u) (\a. st_piV S (c_relSpace (st_core S) a) (\r.
      st_piV S (st_typeU S v) (\d. st_piV S (st_piV S a (\x. d)) (\f.
        st_piV S (c_quotInvSpace (st_core S) a r f) (\h. st_piV S (c_quotSet (st_core S) u a r) (\q. d)))))))`,
  SIMP_TAC[ST_PIV_CORE; st_mem; st_typeU; st_univ; C_QUOTLIFTV_MEM; SET_THEORY]);;
let QUOT_MK_VALUE_MEM = prove
 (`!S u. SetTheory S ==> st_mem S (c_quotMkV (st_core S) u)
    (st_piV S (st_typeU S u) (\a. st_piV S (c_relSpace (st_core S) a) (\r. st_piV S a (\x. c_quotSet (st_core S) u a r))))`,
  SIMP_TAC[ST_PIV_CORE; st_mem; st_typeU; st_univ; C_QUOTMKV_MEM; SET_THEORY]);;
let QUOT_LIFT_SPINE_DOMAINS = prove
 (`!S u v a r d f h q. SetTheory S /\ spine_slots S (c_quotLiftV (st_core S) u v) [a;r;d;f;h;q] /\
    ~(spine_apps S (c_quotLiftV (st_core S) u v) [a;r;d;f;h;q] = st_pt S) ==>
    st_mem S a (st_typeU S u) /\ st_mem S r (c_relSpace (st_core S) a) /\ st_mem S d (st_typeU S v) /\
    st_mem S f (st_piV S a (\x. d)) /\ st_mem S h (c_quotInvSpace (st_core S) a r f) /\
    st_mem S q (c_quotSet (st_core S) u a r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `c_quotLiftV (st_core S) u v`; `a:V`; `[r:V;d;f;h;q]`; `st_typeU S u`;
    `\a:V. st_piV S (c_relSpace (st_core S) a) (\r. st_piV S (st_typeU S v) (\d.
      st_piV S (st_piV S a (\x. d)) (\f. st_piV S (c_quotInvSpace (st_core S) a r f) (\h.
        st_piV S (c_quotSet (st_core S) u a r) (\q. d)))))`] SPINE_SLOTS_TYPED_CONS)) THEN
  ASM_SIMP_TAC[QUOT_LIFT_VALUE_MEM] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `st_app S (c_quotLiftV (st_core S) u v) a`; `r:V`; `[d:V;f;h;q]`;
    `c_relSpace (st_core S) a`; `\r:V. st_piV S (st_typeU S v) (\d. st_piV S (st_piV S a (\x. d)) (\f.
      st_piV S (c_quotInvSpace (st_core S) a r f) (\h. st_piV S (c_quotSet (st_core S) u a r) (\q. d))))`] SPINE_SLOTS_TYPED_CONS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `st_app S (st_app S (c_quotLiftV (st_core S) u v) a) r`;
    `d:V`; `f:V`; `h:V`; `q:V`; `st_typeU S v`; `\d:V. st_piV S a (\x. d)`;
    `\d:V. \f:V. c_quotInvSpace (st_core S) a r f`; `\d:V. \f:V. \h:V. c_quotSet (st_core S) u a r`;
    `\d:V. \f:V. \h:V. \q:V. d`] SPINE_SLOTS_FOUR)) THEN ASM_REWRITE_TAC[]);;
let QUOT_MK_SPINE_DOMAINS = prove
 (`!S u a r x. SetTheory S /\ spine_slots S (c_quotMkV (st_core S) u) [a;r;x] /\
    ~(spine_apps S (c_quotMkV (st_core S) u) [a;r;x] = st_pt S) ==>
    st_mem S a (st_typeU S u) /\ st_mem S r (c_relSpace (st_core S) a) /\ st_mem S x a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `c_quotMkV (st_core S) u`; `a:V`; `[r:V;x]`; `st_typeU S u`;
    `\a:V. st_piV S (c_relSpace (st_core S) a) (\r. st_piV S a (\x. c_quotSet (st_core S) u a r))`] SPINE_SLOTS_TYPED_CONS)) THEN
  ASM_SIMP_TAC[QUOT_MK_VALUE_MEM] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `st_app S (c_quotMkV (st_core S) u) a`; `r:V`; `[x:V]`; `c_relSpace (st_core S) a`;
    `\r:V. st_piV S a (\x. c_quotSet (st_core S) u a r)`] SPINE_SLOTS_TYPED_CONS)) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `st_app S (st_app S (c_quotMkV (st_core S) u) a) r`; `x:V`; `[]:V list`; `a:V`;
    `\x:V. c_quotSet (st_core S) u a r`] SPINE_SLOTS_TYPED_CONS)) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let QUOT_POSITIVE_MEMBER_NOT_POINT = prove
 (`!S u a r q. SetTheory S /\ ~(u = 0) /\ st_mem S q (c_quotSet (st_core S) u a r) ==> ~(q = st_pt S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`st_core S`; `u:num`; `a:V`; `r:V`; `q:V`] C_QUOTCLASS_SURJ) THEN
  ASM_REWRITE_TAC[GSYM SET_THEORY; GSYM st_mem] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:V` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[c_quotClass; st_pt] THEN ASM_MESON_TAC[C_PT_NE_KPAIR; SET_THEORY]);;
let QUOT_MK_SPINE_VALUE = prove
 (`!S u a r x. SetTheory S /\ st_mem S a (st_typeU S u) /\ st_mem S r (c_relSpace (st_core S) a) /\ st_mem S x a ==>
    spine_apps S (c_quotMkV (st_core S) u) [a;r;x] = c_quotClass (st_core S) u a r x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[spine_apps; st_app] THEN MATCH_MP_TAC C_QUOTMKV_APP THEN
  ASM_REWRITE_TAC[GSYM SET_THEORY; GSYM st_mem; GSYM st_univ; GSYM st_typeU]);;
let QUOT_CLASS_ALIGNED = prove
 (`!S u u' a r a' r' x q. SetTheory S /\ st_mem S a (st_typeU S u) /\ st_mem S a' (st_typeU S u') /\
    st_mem S x a' /\ q = c_quotClass (st_core S) u' a' r' x /\ st_mem S q (c_quotSet (st_core S) u a r) /\
    (~(u = 0) \/ u' = u) ==> st_mem S x a /\ q = c_quotClass (st_core S) u a r x`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `~(q = st_pt S)` ASSUME_TAC THENL [ASM_MESON_TAC[QUOT_POSITIVE_MEMBER_NOT_POINT]; ALL_TAC] THEN
    SUBGOAL_THEN `~(u' = 0)` ASSUME_TAC THENL [ASM_MESON_TAC[c_quotClass; st_pt]; ALL_TAC] THEN
    MP_TAC(ISPECL [`st_core S`; `u:num`; `u':num`; `a:V`; `r:V`; `a':V`; `r':V`; `x:V`] C_QUOTCLASS_OF_MEM_POS) THEN
    ASM_REWRITE_TAC[GSYM SET_THEORY; GSYM st_mem] THEN ASM_MESON_TAC[];
    UNDISCH_TAC `(u':num) = u` THEN DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`st_core S`; `u:num`; `a:V`; `r:V`; `a':V`; `r':V`; `x:V`] C_QUOTCLASS_OF_MEM) THEN
    ASM_REWRITE_TAC[GSYM SET_THEORY; GSYM st_mem; GSYM st_univ; GSYM st_typeU] THEN ASM_MESON_TAC[]]);;
let QUOT_LIFT_CLASS_BETA = prove
 (`!S u v a r d f h x. SetTheory S /\ st_mem S a (st_typeU S u) /\ st_mem S r (c_relSpace (st_core S) a) /\
    st_mem S d (st_typeU S v) /\ st_mem S f (st_piV S a (\x. d)) /\ st_mem S h (c_quotInvSpace (st_core S) a r f) /\ st_mem S x a ==>
    spine_apps S (c_quotLiftV (st_core S) u v) [a;r;d;f;h;c_quotClass (st_core S) u a r x] = st_app S f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[spine_apps; st_app] THEN
  SUBGOAL_THEN `c_quotClass (st_core S) u a r x =
    c_app (st_core S) (c_app (st_core S) (c_app (st_core S) (c_quotMkV (st_core S) u) a) r) x` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC C_QUOTMKV_APP THEN
    ASM_REWRITE_TAC[GSYM SET_THEORY; GSYM st_mem; GSYM st_univ; GSYM st_typeU]; ALL_TAC] THEN
  MATCH_MP_TAC C_QUOTLIFTV_BETA THEN
  ASM_SIMP_TAC[GSYM SET_THEORY; GSYM st_mem; GSYM st_univ; GSYM st_typeU; GSYM ST_PIV_CORE]);;
let QUOT_LIFT_SPINE_EQUATION = prove
 (`!S u v u' a r d f h a' r' x.
    let q = spine_apps S (c_quotMkV (st_core S) u') [a';r';x] in
    SetTheory S /\ spine_slots S (c_quotLiftV (st_core S) u v) [a;r;d;f;h;q] /\
    ~(spine_apps S (c_quotLiftV (st_core S) u v) [a;r;d;f;h;q] = st_pt S) /\
    spine_slots S (c_quotMkV (st_core S) u') [a';r';x] /\
    (~(u = 0) \/ (u' = u /\ st_mem S a' (st_typeU S u') /\ st_mem S r' (c_relSpace (st_core S) a') /\ st_mem S x a')) ==>
    st_mem S x a /\ spine_apps S (c_quotLiftV (st_core S) u v) [a;r;d;f;h;q] =
      spine_apps S (quot_liftTower S u v) [a;r;d;f;h;x]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `q = spine_apps S (c_quotMkV (st_core S) u') [a';r';x]` THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `st_mem S a (st_typeU S u) /\ st_mem S r (c_relSpace (st_core S) a) /\ st_mem S d (st_typeU S v) /\
    st_mem S f (st_piV S a (\x. d)) /\ st_mem S h (c_quotInvSpace (st_core S) a r f) /\ st_mem S q (c_quotSet (st_core S) u a r)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[QUOT_LIFT_SPINE_DOMAINS]; ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S a' (st_typeU S u') /\ st_mem S r' (c_relSpace (st_core S) a') /\ st_mem S x a'` STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `u = 0` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC QUOT_MK_SPINE_DOMAINS THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[QUOT_POSITIVE_MEMBER_NOT_POINT]; ALL_TAC] THEN
  SUBGOAL_THEN `q = c_quotClass (st_core S) u' a' r' x` ASSUME_TAC THENL [ASM_MESON_TAC[QUOT_MK_SPINE_VALUE]; ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S x a /\ q = c_quotClass (st_core S) u a r x` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC QUOT_CLASS_ALIGNED THEN MAP_EVERY EXISTS_TAC [`u':num`; `a':V`; `r':V`] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `spine_apps S (c_quotLiftV (st_core S) u v) [a;r;d;f;h;q] = st_app S f x` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[ASSUME `q = c_quotClass (st_core S) u a r x`] THEN
    MATCH_MP_TAC QUOT_LIFT_CLASS_BETA THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[QUOT_LIFT_TOWER_APP]);;
let QUOT_SPACES_ISTY = prove
 (`!S a r f. SetTheory S ==> st_IsTy S (c_relSpace (st_core S) a) /\
    st_IsTy S (c_quotInvSpace (st_core S) a r f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c_relSpace; c_quotInvSpace] THEN
  ASM_SIMP_TAC[GSYM ST_PIV_CORE; ST_ISTY_PIV]);;
let QUOT_LIFT_TOWER_SLOTS = prove
 (`!S u v a r d f h x. SetTheory S /\ st_mem S a (st_typeU S u) /\ st_mem S r (c_relSpace (st_core S) a) /\
    st_mem S d (st_typeU S v) /\ st_mem S f (st_piV S a (\x. d)) /\ st_mem S h (c_quotInvSpace (st_core S) a r f) /\ st_mem S x a ==>
    spine_slots S (quot_liftTower S u v) [a;r;d;f;h;x]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `quot_liftTower S u v`; `a:V`; `r:V`; `d:V`; `st_typeU S u`;
    `\a:V. c_relSpace (st_core S) a`; `\a:V. \r:V. st_typeU S v`;
    `\a:V. \r:V. \d:V. st_piV S (st_piV S a (\x. d)) (\f. st_piV S (c_quotInvSpace (st_core S) a r f) (\h. st_piV S a (\x. d)))`]
    SPINE_SLOTS_THREE_TYPED)) THEN
  ASM_SIMP_TAC[GSYM QUOT_LIFT_TOWER_TYPE; QUOT_LIFT_TOWER_MEM; ST_ISTY_TYPEU; QUOT_SPACES_ISTY] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `spine_apps S (quot_liftTower S u v) [a;r;d]`; `f:V`; `h:V`; `x:V`;
    `st_piV S a (\x. d)`; `\f:V. c_quotInvSpace (st_core S) a r f`; `\f:V. \h:V. (a:V)`; `\f:V. \h:V. \x:V. (d:V)`]
    SPINE_SLOTS_THREE_TYPED)) THEN
  ASM_SIMP_TAC[ST_ISTY_PIV; QUOT_SPACES_ISTY] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]; ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`[a:V;r;d]`; `[f:V;h;x]`; `S:st_ops`; `quot_liftTower S u v`] SPINE_SLOTS_APPEND) THEN
  ASM_REWRITE_TAC[APPEND]);;
let quot_spine_values_theorems = [
 "QUOT_LIFT_VALUE_MEM",QUOT_LIFT_VALUE_MEM;
 "QUOT_MK_VALUE_MEM",QUOT_MK_VALUE_MEM;
 "QUOT_LIFT_SPINE_DOMAINS",QUOT_LIFT_SPINE_DOMAINS;
 "QUOT_MK_SPINE_DOMAINS",QUOT_MK_SPINE_DOMAINS;
 "QUOT_POSITIVE_MEMBER_NOT_POINT",QUOT_POSITIVE_MEMBER_NOT_POINT;
 "QUOT_MK_SPINE_VALUE",QUOT_MK_SPINE_VALUE;
 "QUOT_CLASS_ALIGNED",QUOT_CLASS_ALIGNED;
 "QUOT_LIFT_CLASS_BETA",QUOT_LIFT_CLASS_BETA;
 "QUOT_LIFT_SPINE_EQUATION",QUOT_LIFT_SPINE_EQUATION;
 "QUOT_SPACES_ISTY",QUOT_SPACES_ISTY;
 "QUOT_LIFT_TOWER_SLOTS",QUOT_LIFT_TOWER_SLOTS];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[QUOT SPINE VALUES VERIFIED] %s\n%!" name) quot_spine_values_theorems;;
