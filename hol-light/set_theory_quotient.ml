(* Tagged quotients, Derive/Quot.lean and SetModel/Value.lean.
   A class at a positive level is a Kuratowski pair, never the proof point. *)
let C_QUOTREL_RULES,C_QUOTREL_INDUCT,C_QUOTREL_CASES = new_inductive_definition
 `(!C a r x y. c_mem (C:A set_core) x a /\ c_mem C y a /\
     (?w. c_mem C w (c_app C (c_app C r x) y)) ==> c_quotRel C a r x y) /\
  (!C a r x. c_mem (C:A set_core) x a ==> c_quotRel C a r x x) /\
  (!C a r x y. c_quotRel (C:A set_core) a r x y ==> c_quotRel C a r y x) /\
  (!C a r x y z. c_quotRel (C:A set_core) a r x y /\ c_quotRel C a r y z
     ==> c_quotRel C a r x z)`;;
let c_qclass = new_definition
 `c_qclass (C:A set_core) a r x = c_sep C a (\y. c_quotRel C a r x y)`;;
let () = Printf.printf "[QUOTIENT CHECK] C_MEM_QCLASS\n%!";;
let C_MEM_QCLASS = prove
 (`!C a r x y. SetTheoryCore (C:A set_core)
    ==> (c_mem C y (c_qclass C a r x) <=> c_mem C y a /\ c_quotRel C a r x y)`,
  SIMP_TAC[c_qclass; C_MEM_SEP]);;
let () = Printf.printf "[QUOTIENT CHECK] C_SELF_MEM_QCLASS\n%!";;
let C_SELF_MEM_QCLASS = prove
 (`!C a r x. SetTheoryCore (C:A set_core) /\ c_mem C x a ==> c_mem C x (c_qclass C a r x)`,
  SIMP_TAC[C_MEM_QCLASS; C_QUOTREL_RULES]);;
let () = Printf.printf "[QUOTIENT CHECK] C_QCLASS_EQ_OF_REL\n%!";;
let C_QCLASS_EQ_OF_REL = prove
 (`!C a r x y. SetTheoryCore (C:A set_core) /\ c_quotRel C a r x y
    ==> c_qclass C a r x = c_qclass C a r y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC C_EXT THEN
  EXISTS_TAC `C:A set_core` THEN ASM_SIMP_TAC[C_MEM_QCLASS] THEN
  ASM_MESON_TAC[C_QUOTREL_RULES]);;
let () = Printf.printf "[QUOTIENT CHECK] C_REL_OF_QCLASS_EQ\n%!";;
let C_REL_OF_QCLASS_EQ = prove
 (`!C a r x y. SetTheoryCore (C:A set_core) /\ c_mem C x a /\
     c_qclass C a r x = c_qclass C a r y ==> c_quotRel C a r x y`,
  MESON_TAC[C_SELF_MEM_QCLASS; C_MEM_QCLASS; C_QUOTREL_RULES]);;
let c_quotClass = new_definition
 `c_quotClass (C:A set_core) u a r x =
    if u = 0 then c_pt C else c_kpair C (c_empty C) (c_qclass C a r x)`;;
let c_quotSet = new_definition
 `c_quotSet (C:A set_core) u a r = c_image C (c_quotClass C u a r) a`;;
let () = Printf.printf "[QUOTIENT CHECK] C_QUOTCLASS_MEM\n%!";;
let C_QUOTCLASS_MEM = prove
 (`!C u a r x. SetTheoryCore (C:A set_core) /\ c_mem C x a
    ==> c_mem C (c_quotClass C u a r x) (c_quotSet C u a r)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[c_quotSet; C_MEM_IMAGE] THEN ASM_MESON_TAC[]);;
let () = Printf.printf "[QUOTIENT CHECK] C_QUOTCLASS_SURJ\n%!";;
let C_QUOTCLASS_SURJ = prove
 (`!C u a r q. SetTheoryCore (C:A set_core) /\ c_mem C q (c_quotSet C u a r)
    ==> ?x. c_mem C x a /\ q = c_quotClass C u a r x`,
  REWRITE_TAC[c_quotSet] THEN MESON_TAC[C_MEM_IMAGE]);;
let C_QUOTCLASS_OF_MEM_POS = prove
 (`!C u v a r b s x. SetTheoryCore (C:A set_core) /\ ~(u = 0) /\ ~(v = 0) /\
     c_mem C x b /\ c_mem C (c_quotClass C v b s x) (c_quotSet C u a r)
    ==> c_mem C x a /\ c_quotClass C v b s x = c_quotClass C u a r x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (ISPECL [`C:A set_core`; `u:num`; `a:A`; `r:A`; `c_quotClass (C:A set_core) v b s x`]
    C_QUOTCLASS_SURJ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `c_qclass (C:A set_core) b s x = c_qclass C a r y` ASSUME_TAC THENL
  [ASM_MESON_TAC[c_quotClass; C_KPAIR_INJ]; ALL_TAC] THEN
  SUBGOAL_THEN `c_mem (C:A set_core) x a /\ c_quotRel C a r y x` STRIP_ASSUME_TAC THENL
  [ASM_MESON_TAC[C_SELF_MEM_QCLASS; C_MEM_QCLASS];
   ASM_REWRITE_TAC[c_quotClass] THEN AP_TERM_TAC THEN ASM_MESON_TAC[C_QCLASS_EQ_OF_REL]]);;
let C_QUOTCLASS_OF_MEM = prove
 (`!C u a r b s x. SetTheoryCore (C:A set_core) /\ c_mem C a (c_tyU C u) /\
     c_mem C b (c_tyU C u) /\ c_mem C x b /\
     c_mem C (c_quotClass C u b s x) (c_quotSet C u a r)
    ==> c_mem C x a /\ c_quotClass C u b s x = c_quotClass C u a r x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `u = 0` THENL
  [MP_TAC (ISPECL [`C:A set_core`; `u:num`; `a:A`; `r:A`; `c_quotClass (C:A set_core) u b s x`]
    C_QUOTCLASS_SURJ) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
   ASM_REWRITE_TAC[c_quotClass] THEN ASM_MESON_TAC[C_TYU_ZERO; C_MEM_PROP];
   ASM_MESON_TAC[C_QUOTCLASS_OF_MEM_POS]]);;
let () = Printf.printf "[QUOTIENT CHECK] C_QUOT_SOUND\n%!";;
let C_QUOT_SOUND = prove
 (`!C u a r x y w. SetTheoryCore (C:A set_core) /\ c_mem C x a /\ c_mem C y a /\
    c_mem C w (c_app C (c_app C r x) y)
    ==> c_quotClass C u a r x = c_quotClass C u a r y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_quotClass] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  ASM_MESON_TAC[C_QCLASS_EQ_OF_REL; C_QUOTREL_RULES]);;
let c_qrep = new_definition
 `c_qrep (C:A set_core) u a r q =
   if (?x. c_mem C x a /\ q = c_quotClass C u a r x)
   then @x. c_mem C x a /\ q = c_quotClass C u a r x else c_empty C`;;
let () = Printf.printf "[QUOTIENT CHECK] C_QREP_SPEC\n%!";;
let C_QREP_SPEC = prove
 (`!C u a r q. SetTheoryCore (C:A set_core) /\ c_mem C q (c_quotSet C u a r)
    ==> c_mem C (c_qrep C u a r q) a /\ q = c_quotClass C u a r (c_qrep C u a r q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_qrep] THEN
  SUBGOAL_THEN `?x. c_mem (C:A set_core) x a /\ q = c_quotClass C u a r x` ASSUME_TAC THENL
  [ASM_MESON_TAC[C_QUOTCLASS_SURJ]; ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN ASM_REWRITE_TAC[]]);;
let c_quotInvariant = new_definition
 `c_quotInvariant (C:A set_core) a r f <=>
    !x y. c_mem C x a /\ c_mem C y a /\ (?w. c_mem C w (c_app C (c_app C r x) y))
      ==> c_app C f x = c_app C f y`;;
let () = Printf.printf "[QUOTIENT CHECK] C_QUOTREL_APP_EQ\n%!";;
let C_QUOTREL_APP_EQ = prove
 (`!C a r x y. c_quotRel (C:A set_core) a r x y
    ==> !f. c_quotInvariant C a r f ==> c_app C f x = c_app C f y`,
  MATCH_MP_TAC C_QUOTREL_INDUCT THEN REWRITE_TAC[c_quotInvariant] THEN MESON_TAC[]);;
let () = Printf.printf "[QUOTIENT CHECK] C_QUOTCLASS_APP_EQ\n%!";;
let C_QUOTCLASS_APP_EQ = prove
 (`!C u a r f x y. SetTheoryCore (C:A set_core) /\ c_mem C a (c_tyU C u) /\
     c_mem C x a /\ c_mem C y a /\ c_quotInvariant C a r f /\
     c_quotClass C u a r x = c_quotClass C u a r y
    ==> c_app C f x = c_app C f y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `u = 0` THENL
  [SUBGOAL_THEN `(x:A) = y` SUBST1_TAC THENL
   [ASM_MESON_TAC[C_TYU_ZERO; C_MEM_PROP]; REFL_TAC];
   SUBGOAL_THEN `c_qclass (C:A set_core) a r x = c_qclass C a r y` ASSUME_TAC THENL
   [ASM_MESON_TAC[c_quotClass; C_KPAIR_INJ];
    ASM_MESON_TAC[C_QUOTREL_APP_EQ; C_REL_OF_QCLASS_EQ]]]);;
let () = Printf.printf "[QUOTIENT CHECK] C_STRICT_QUOTSET\n%!";;
let C_STRICT_QUOTSET = prove
 (`!C u a r. SetTheoryCore (C:A set_core) /\ ~(u = 0) ==> c_strict C (c_quotSet C u a r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_STRICT] THEN CONJ_TAC THENL
  [DISCH_TAC THEN
   SUBGOAL_THEN `c_mem (C:A set_core) (c_ptTag C) (c_quotSet C u a r)` ASSUME_TAC THENL
   [ASM_MESON_TAC[C_PT_INHABITED]; ASM_MESON_TAC[C_QUOTCLASS_SURJ; c_quotClass; C_PTTAG_NE_KPAIR]];
   ASM_MESON_TAC[C_QUOTCLASS_SURJ; c_quotClass; C_PT_NE_KPAIR]]);;
let () = Printf.printf "[QUOTIENT CHECK] C_QUOTSET_MEM_TYU\n%!";;
let C_QUOTSET_MEM_TYU = prove
 (`!C u a r. SetTheoryCore (C:A set_core) /\ c_mem C a (c_tyU C u)
    ==> c_mem C (c_quotSet C u a r) (c_tyU C u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `u = 0` THENL
  [ASM_REWRITE_TAC[C_TYU_ZERO] THEN ASM_SIMP_TAC[C_MEM_PROP] THEN
   ASM_MESON_TAC[C_QUOTCLASS_SURJ; c_quotClass];
   ASM_SIMP_TAC[C_MEM_TYU] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `c_mem (C:A set_core) a (c_tg C u)` ASSUME_TAC THENL
    [ASM_MESON_TAC[C_MEM_TYU]; ALL_TAC] THEN
    SUBGOAL_THEN `c_tg_universe (C:A set_core) (c_tg C u)` ASSUME_TAC THENL
    [ASM_MESON_TAC[C_TG_POS]; ALL_TAC] THEN
    REWRITE_TAC[c_quotSet] THEN MATCH_MP_TAC C_TG_IMAGE_MEM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[c_quotClass] THEN
    MATCH_MP_TAC C_TG_KPAIR_MEM THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
    [ASM_MESON_TAC[C_TG_EMPTY_MEM]; REWRITE_TAC[c_qclass] THEN ASM_MESON_TAC[C_TG_SEP_MEM]];
    REWRITE_TAC[C_IS_TY] THEN DISJ2_TAC THEN ASM_MESON_TAC[C_STRICT_QUOTSET]]]);;
let c_quotLift = new_definition
 `c_quotLift (C:A set_core) u a r f =
    c_lamV C (c_quotSet C u a r) (\q. c_app C f (c_qrep C u a r q))`;;
let () = Printf.printf "[QUOTIENT CHECK] C_QUOTLIFT_APP\n%!";;
let C_QUOTLIFT_APP = prove
 (`!C u a r f q. SetTheoryCore (C:A set_core) /\ c_mem C q (c_quotSet C u a r)
    ==> c_app C (c_quotLift C u a r f) q = c_app C f (c_qrep C u a r q)`,
  SIMP_TAC[c_quotLift; C_APP_LAMV]);;
let () = Printf.printf "[QUOTIENT CHECK] C_QUOTLIFT_MEM\n%!";;
let C_QUOTLIFT_MEM = prove
 (`!C u a r f b. SetTheoryCore (C:A set_core) /\ c_mem C f (c_piV C a (\x. b)) /\ c_isTy C b
    ==> c_mem C (c_quotLift C u a r f) (c_piV C (c_quotSet C u a r) (\q. b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_quotLift] THEN
  MATCH_MP_TAC C_LAMV_MEM THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[C_APP_MEM_PIV; C_QREP_SPEC]);;
let () = Printf.printf "[QUOTIENT CHECK] C_QUOTLIFT_BETA\n%!";;
let C_QUOTLIFT_BETA = prove
 (`!C u a r f x. SetTheoryCore (C:A set_core) /\ c_mem C a (c_tyU C u) /\
     c_mem C x a /\ c_quotInvariant C a r f
    ==> c_app C (c_quotLift C u a r f) (c_quotClass C u a r x) = c_app C f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[C_QUOTLIFT_APP; C_QUOTCLASS_MEM] THEN
  MATCH_MP_TAC (ISPECL [`C:A set_core`; `u:num`; `a:A`; `r:A`; `f:A`;
    `c_qrep (C:A set_core) u a r (c_quotClass C u a r x)`; `x:A`] C_QUOTCLASS_APP_EQ) THEN
  ASM_MESON_TAC[C_QREP_SPEC; C_QUOTCLASS_MEM]);;
