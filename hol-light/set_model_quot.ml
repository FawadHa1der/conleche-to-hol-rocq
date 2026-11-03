(* Value towers for all five pinned Quot constants, following
   SetModel/Value.lean and Semantics/BasisOk.lean. *)
let c_eqv = new_definition
 `c_eqv (C:A set_core) a b = c_truthVal C (a = b)`;;
let C_MEM_EQV = prove
 (`!C a b h. SetTheoryCore (C:A set_core)
    ==> (c_mem C h (c_eqv C a b) <=> a = b /\ h = c_pt C)`,
  SIMP_TAC[c_eqv; C_MEM_TRUTHVAL]);;
let C_EQV_MEM_PROP = prove
 (`!C a b. SetTheoryCore (C:A set_core) ==> c_mem C (c_eqv C a b) (c_prop C)`,
  SIMP_TAC[c_eqv; C_TRUTHVAL_IN_PROP]);;
let C_LAMV_PT = prove
 (`!C a. c_lamV (C:A set_core) a (\x. c_pt C) = c_pt C`,
  SIMP_TAC[c_lamV; c_lamR; C_PTN_ZERO]);;
let C_PT_MEM_PIV = prove
 (`!C a b. SetTheoryCore (C:A set_core) /\
    (!x. c_mem C x a ==> c_mem C (c_pt C) (b x)) /\
    (!x. c_mem C x a ==> c_isTy C (b x))
    ==> c_mem C (c_pt C) (c_piV C a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (ISPECL [`C:A set_core`; `a:A`; `b:A->A`; `\x:A. c_pt (C:A set_core)`] C_LAMV_MEM) THEN
  ASM_REWRITE_TAC[C_LAMV_PT]);;

let c_relSpace = new_definition
 `c_relSpace (C:A set_core) a = c_piV C a (\x. c_piV C a (\y. c_tyU C 0))`;;
let c_quotV = new_definition
 `c_quotV (C:A set_core) u = c_lamV C (c_tyU C u) (\a.
    c_lamV C (c_relSpace C a) (\r. c_quotSet C u a r))`;;
let c_quotMkV = new_definition
 `c_quotMkV (C:A set_core) u = c_lamV C (c_tyU C u) (\a.
    c_lamV C (c_relSpace C a) (\r. c_lamV C a (\x. c_quotClass C u a r x)))`;;
let c_quotInvSpace = new_definition
 `c_quotInvSpace (C:A set_core) a r f = c_piV C a (\x. c_piV C a (\y.
    c_piV C (c_app C (c_app C r x) y) (\h. c_eqv C (c_app C f x) (c_app C f y))))`;;
let c_quotLiftV = new_definition
 `c_quotLiftV (C:A set_core) u v = c_lamV C (c_tyU C u) (\a.
    c_lamV C (c_relSpace C a) (\r. c_lamV C (c_tyU C v) (\b.
      c_lamV C (c_piV C a (\x. b)) (\f.
        c_lamV C (c_quotInvSpace C a r f) (\h. c_quotLift C u a r f)))))`;;
let c_quotIndMotive = new_definition
 `c_quotIndMotive (C:A set_core) u a r = c_piV C (c_quotSet C u a r) (\q. c_tyU C 0)`;;
let c_quotIndMinor = new_definition
 `c_quotIndMinor (C:A set_core) u a r motive = c_piV C a (\x. c_app C motive (c_quotClass C u a r x))`;;
let c_quotIndV = new_definition `c_quotIndV (C:A set_core) = c_pt C`;;
let c_quotSoundV = new_definition `c_quotSoundV (C:A set_core) = c_pt C`;;

let C_QUOTV_APP = prove
 (`!C u a r. SetTheoryCore (C:A set_core) /\ c_mem C a (c_tyU C u) /\ c_mem C r (c_relSpace C a)
    ==> c_app C (c_app C (c_quotV C u) a) r = c_quotSet C u a r`,
  SIMP_TAC[c_quotV; C_APP_LAMV]);;
let C_QUOTMKV_APP = prove
 (`!C u a r x. SetTheoryCore (C:A set_core) /\ c_mem C a (c_tyU C u) /\
    c_mem C r (c_relSpace C a) /\ c_mem C x a
    ==> c_app C (c_app C (c_app C (c_quotMkV C u) a) r) x = c_quotClass C u a r x`,
  SIMP_TAC[c_quotMkV; C_APP_LAMV]);;
let C_QUOTV_MEM = prove
 (`!C u. SetTheoryCore (C:A set_core) ==> c_mem C (c_quotV C u)
    (c_piV C (c_tyU C u) (\a. c_piV C (c_relSpace C a) (\r. c_tyU C u)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_quotV] THEN
  MATCH_MP_TAC C_LAMV_MEM THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN MATCH_MP_TAC C_LAMV_MEM THEN
  ASM_SIMP_TAC[C_QUOTSET_MEM_TYU; C_IS_TY; C_STRICT_TYU]);;
let C_QUOTMKV_MEM = prove
 (`!C u. SetTheoryCore (C:A set_core) ==> c_mem C (c_quotMkV C u)
    (c_piV C (c_tyU C u) (\a. c_piV C (c_relSpace C a) (\r.
      c_piV C a (\x. c_quotSet C u a r))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_quotMkV] THEN
  MATCH_MP_TAC C_LAMV_MEM THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN MATCH_MP_TAC C_LAMV_MEM THEN
  ASM_SIMP_TAC[C_IS_TY_PIV] THEN X_GEN_TAC `r:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC C_LAMV_MEM THEN ASM_SIMP_TAC[C_QUOTCLASS_MEM] THEN
  ASM_MESON_TAC[C_IS_TY_OF_MEM_TYU; C_QUOTSET_MEM_TYU]);;

let C_QUOTINV_OF_MEM = prove
 (`!C a r f h. SetTheoryCore (C:A set_core) /\ c_mem C h (c_quotInvSpace C a r f)
    ==> c_quotInvariant C a r f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c_quotInvariant; c_quotInvSpace] THEN
  STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `c_mem (C:A set_core) (c_app C h x)
    (c_piV C a (\y. c_piV C (c_app C (c_app C r x) y)
      (\h. c_eqv C (c_app C f x) (c_app C f y))))` ASSUME_TAC THENL
  [MATCH_MP_TAC (BETA_RULE (ISPECL [`C:A set_core`; `a:A`;
     `\x:A. c_piV (C:A set_core) a (\y. c_piV C (c_app C (c_app C r x) y)
       (\h. c_eqv C (c_app C f x) (c_app C f y)))`; `h:A`; `x:A`] C_APP_MEM_PIV)) THEN
   ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `c_mem (C:A set_core) (c_app C (c_app C h x) y)
    (c_piV C (c_app C (c_app C r x) y) (\h. c_eqv C (c_app C f x) (c_app C f y)))`
    ASSUME_TAC THENL
  [MATCH_MP_TAC (BETA_RULE (ISPECL [`C:A set_core`; `a:A`;
    `\y:A. c_piV (C:A set_core) (c_app C (c_app C r x) y)
      (\h. c_eqv C (c_app C f x) (c_app C f y))`; `c_app (C:A set_core) h x`; `y:A`]
    C_APP_MEM_PIV)) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `c_mem (C:A set_core) (c_app C (c_app C (c_app C h x) y) w)
    (c_eqv C (c_app C f x) (c_app C f y))` MP_TAC THENL
  [MATCH_MP_TAC (BETA_RULE (ISPECL [`C:A set_core`; `c_app (C:A set_core) (c_app C r x) y`;
    `\h:A. c_eqv (C:A set_core) (c_app C f x) (c_app C f y)`;
    `c_app (C:A set_core) (c_app C h x) y`; `w:A`] C_APP_MEM_PIV)) THEN ASM_REWRITE_TAC[];
   ASM_SIMP_TAC[C_MEM_EQV]]);;

let C_QUOTLIFTV_APP = prove
 (`!C u v a r b f h. SetTheoryCore (C:A set_core) /\ c_mem C a (c_tyU C u) /\
    c_mem C r (c_relSpace C a) /\ c_mem C b (c_tyU C v) /\
    c_mem C f (c_piV C a (\x. b)) /\ c_mem C h (c_quotInvSpace C a r f)
    ==> c_app C (c_app C (c_app C (c_app C (c_app C (c_quotLiftV C u v) a) r) b) f) h =
      c_quotLift C u a r f`,
  SIMP_TAC[c_quotLiftV; C_APP_LAMV]);;
let C_QUOTLIFTV_MEM = prove
 (`!C u v. SetTheoryCore (C:A set_core) ==> c_mem C (c_quotLiftV C u v)
    (c_piV C (c_tyU C u) (\a. c_piV C (c_relSpace C a) (\r.
      c_piV C (c_tyU C v) (\b. c_piV C (c_piV C a (\x. b)) (\f.
        c_piV C (c_quotInvSpace C a r f) (\h. c_piV C (c_quotSet C u a r) (\q. b)))))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_quotLiftV] THEN
  MATCH_MP_TAC C_LAMV_MEM THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC C_LAMV_MEM THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `r:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC C_LAMV_MEM THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `b:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC C_LAMV_MEM THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `f:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC C_LAMV_MEM THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  ASM_MESON_TAC[C_QUOTLIFT_MEM; C_IS_TY_OF_MEM_TYU]);;
let C_QUOTLIFTV_BETA = prove
 (`!C u v a r b f h x. SetTheoryCore (C:A set_core) /\ c_mem C a (c_tyU C u) /\
    c_mem C r (c_relSpace C a) /\ c_mem C b (c_tyU C v) /\
    c_mem C f (c_piV C a (\x. b)) /\ c_mem C h (c_quotInvSpace C a r f) /\ c_mem C x a
    ==> c_app C (c_app C (c_app C (c_app C (c_app C (c_app C (c_quotLiftV C u v) a) r) b) f) h)
      (c_app C (c_app C (c_app C (c_quotMkV C u) a) r) x) = c_app C f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[C_QUOTLIFTV_APP; C_QUOTMKV_APP] THEN
  MATCH_MP_TAC C_QUOTLIFT_BETA THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[C_QUOTINV_OF_MEM]);;

let C_QUOTIND_FIBRE = prove
 (`!C u a r motive mk q. SetTheoryCore (C:A set_core) /\
    c_mem C motive (c_quotIndMotive C u a r) /\
    c_mem C mk (c_quotIndMinor C u a r motive) /\ c_mem C q (c_quotSet C u a r)
    ==> c_mem C (c_pt C) (c_app C motive q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c_quotIndMotive; c_quotIndMinor] THEN STRIP_TAC THEN
  SUBGOAL_THEN `c_mem (C:A set_core) (c_app C motive q) (c_tyU C 0)` ASSUME_TAC THENL
  [MATCH_MP_TAC (BETA_RULE (ISPECL [`C:A set_core`; `c_quotSet (C:A set_core) u a r`;
    `\q:A. c_tyU (C:A set_core) 0`; `motive:A`; `q:A`] C_APP_MEM_PIV)) THEN ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  MP_TAC (ISPECL [`C:A set_core`; `u:num`; `a:A`; `r:A`; `q:A`] C_QUOTCLASS_SURJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `c_mem (C:A set_core) (c_app C mk x) (c_app C motive (c_quotClass C u a r x))`
    ASSUME_TAC THENL
  [MATCH_MP_TAC (BETA_RULE (ISPECL [`C:A set_core`; `a:A`;
    `\x:A. c_app (C:A set_core) motive (c_quotClass C u a r x)`; `mk:A`; `x:A`] C_APP_MEM_PIV)) THEN
   ASM_REWRITE_TAC[];
   ASM_MESON_TAC[C_MEM_PROP; C_TYU_ZERO]]);;
let C_QUOTIND_FIBRE_ISTY = prove
 (`!C u a r motive q. SetTheoryCore (C:A set_core) /\
    c_mem C motive (c_quotIndMotive C u a r) /\ c_mem C q (c_quotSet C u a r)
    ==> c_isTy C (c_app C motive q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c_quotIndMotive] THEN STRIP_TAC THEN
  MATCH_MP_TAC (ISPECL [`C:A set_core`; `0`; `c_app (C:A set_core) motive q`] C_IS_TY_OF_MEM_TYU) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (BETA_RULE (ISPECL [`C:A set_core`;
    `c_quotSet (C:A set_core) u a r`; `\q:A. c_tyU (C:A set_core) 0`; `motive:A`; `q:A`]
    C_APP_MEM_PIV)) THEN ASM_REWRITE_TAC[]);;
let C_QUOTINDV_MEM = prove
 (`!C u. SetTheoryCore (C:A set_core) ==> c_mem C (c_quotIndV C)
    (c_piV C (c_tyU C u) (\a. c_piV C (c_relSpace C a) (\r.
      c_piV C (c_quotIndMotive C u a r) (\motive.
        c_piV C (c_quotIndMinor C u a r motive) (\mk.
          c_piV C (c_quotSet C u a r) (\q. c_app C motive q))))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_quotIndV] THEN
  MATCH_MP_TAC C_PT_MEM_PIV THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC C_PT_MEM_PIV THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `r:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC C_PT_MEM_PIV THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `motive:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC C_PT_MEM_PIV THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `mk:A` THEN DISCH_TAC THEN MATCH_MP_TAC C_PT_MEM_PIV THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[C_QUOTIND_FIBRE; C_QUOTIND_FIBRE_ISTY]);;
let C_QUOTSOUNDV_MEM = prove
 (`!C u. SetTheoryCore (C:A set_core) ==> c_mem C (c_quotSoundV C)
    (c_piV C (c_tyU C u) (\a. c_piV C (c_relSpace C a) (\r.
      c_piV C a (\x. c_piV C a (\y. c_piV C (c_app C (c_app C r x) y)
        (\h. c_eqv C (c_quotClass C u a r x) (c_quotClass C u a r y)))))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_quotSoundV] THEN
  MATCH_MP_TAC C_PT_MEM_PIV THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC C_PT_MEM_PIV THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `r:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC C_PT_MEM_PIV THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC C_PT_MEM_PIV THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN MATCH_MP_TAC C_PT_MEM_PIV THEN
  ASM_SIMP_TAC[C_IS_TY; C_EQV_MEM_PROP; C_MEM_EQV] THEN
  ASM_MESON_TAC[C_QUOT_SOUND]);;

let quot_value_theorems = [
  "C_MEM_EQV",C_MEM_EQV; "C_EQV_MEM_PROP",C_EQV_MEM_PROP;
  "C_LAMV_PT",C_LAMV_PT; "C_PT_MEM_PIV",C_PT_MEM_PIV;
  "C_QUOTV_APP",C_QUOTV_APP; "C_QUOTMKV_APP",C_QUOTMKV_APP;
  "C_QUOTV_MEM",C_QUOTV_MEM; "C_QUOTMKV_MEM",C_QUOTMKV_MEM;
  "C_QUOTINV_OF_MEM",C_QUOTINV_OF_MEM; "C_QUOTLIFTV_APP",C_QUOTLIFTV_APP;
  "C_QUOTLIFTV_MEM",C_QUOTLIFTV_MEM; "C_QUOTLIFTV_BETA",C_QUOTLIFTV_BETA;
  "C_QUOTIND_FIBRE",C_QUOTIND_FIBRE; "C_QUOTIND_FIBRE_ISTY",C_QUOTIND_FIBRE_ISTY;
  "C_QUOTINDV_MEM",C_QUOTINDV_MEM; "C_QUOTSOUNDV_MEM",C_QUOTSOUNDV_MEM
];;
let () = List.iter (fun (name,th) -> assert(hyp th = []);
  Printf.printf "[QUOT VALUE VERIFIED] %s: %s\n%!" name (string_of_thm th)) quot_value_theorems;;
