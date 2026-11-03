(* The complete equality value tower, following Model/EqTower and
   Semantics/EqTower at the pinned upstream revision. *)
let c_eqV = new_definition
 `c_eqV (C:A set_core) u = c_lamV C (c_tyU C u) (\a.
    c_lamV C a (\x. c_lamV C a (\y. c_eqv C x y)))`;;
let c_eqReflV = new_definition `c_eqReflV (C:A set_core) = c_pt C`;;
let c_eqMotiveSpace = new_definition
 `c_eqMotiveSpace (C:A set_core) v a x = c_piV C a (\y.
    c_piV C (c_eqv C x y) (\h. c_tyU C v))`;;
let c_eqRecV = new_definition
 `c_eqRecV (C:A set_core) u v = c_lamV C (c_tyU C u) (\a. c_lamV C a (\x.
    c_lamV C (c_eqMotiveSpace C v a x) (\motive.
      c_lamV C (c_app C (c_app C motive x) (c_pt C)) (\r.
        c_lamV C a (\y. c_lamV C (c_eqv C x y) (\h. r))))))`;;
let c_eqRecType = new_definition
 `c_eqRecType (C:A set_core) u v = c_piV C (c_tyU C u) (\a. c_piV C a (\x.
    c_piV C (c_eqMotiveSpace C v a x) (\motive.
      c_piV C (c_app C (c_app C motive x) (c_pt C)) (\r.
        c_piV C a (\y. c_piV C (c_eqv C x y) (\h. c_app C (c_app C motive y) h))))))`;;
let () = Printf.printf "[EQ MODEL] C_EQMOTIVE_APPLY\n%!";;
let C_EQMOTIVE_APPLY = prove
 (`!C v a x motive y h. SetTheoryCore (C:A set_core) /\
    c_mem C motive (c_eqMotiveSpace C v a x) /\ c_mem C y a /\ c_mem C h (c_eqv C x y)
    ==> c_mem C (c_app C (c_app C motive y) h) (c_tyU C v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c_eqMotiveSpace] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`C:A set_core`; `a:A`; `\y:A. c_piV (C:A set_core) (c_eqv C x y) (\h:A. c_tyU C v)`;
    `motive:A`; `y:A`] C_APP_MEM_PIV) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`C:A set_core`; `c_eqv (C:A set_core) (x:A) y`; `\h:A. c_tyU (C:A set_core) v`;
    `c_app (C:A set_core) motive y`; `h:A`] C_APP_MEM_PIV) THEN ASM_REWRITE_TAC[]);;
let C_EQV_MEM_ZERO = prove
 (`!C (x:A) y. SetTheoryCore (C:A set_core) ==> c_mem C (c_eqv C x y) (c_tyU C 0)`,
  SIMP_TAC[C_TYU_ZERO; C_EQV_MEM_PROP]);;
let () = Printf.printf "[EQ MODEL] C_EQV_MEM\n%!";;
let C_EQV_MEM = prove
 (`!C u. SetTheoryCore (C:A set_core) ==> c_mem C (c_eqV C u)
    (c_piV C (c_tyU C u) (\a. c_piV C a (\x. c_piV C a (\y. c_tyU C 0))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_eqV] THEN
  MATCH_MP_TAC C_LAMV_MEM THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN MATCH_MP_TAC C_LAMV_MEM THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN MATCH_MP_TAC C_LAMV_MEM THEN
  ASM_SIMP_TAC[C_EQV_MEM_ZERO; C_IS_TY; C_STRICT_TYU]);;
let C_EQV_APP = prove
 (`!C u a x y. SetTheoryCore (C:A set_core) /\ c_mem C a (c_tyU C u) /\ c_mem C x a /\ c_mem C y a
    ==> c_app C (c_app C (c_app C (c_eqV C u) a) x) y = c_eqv C x y`,
  SIMP_TAC[c_eqV; C_APP_LAMV]);;
let () = Printf.printf "[EQ MODEL] C_EQREFLV_MEM\n%!";;
let C_EQREFLV_MEM = prove
 (`!C u. SetTheoryCore (C:A set_core) ==> c_mem C (c_eqReflV C)
    (c_piV C (c_tyU C u) (\a. c_piV C a (\x. c_eqv C x x)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_eqReflV] THEN
  MATCH_MP_TAC C_PT_MEM_PIV THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN MATCH_MP_TAC C_PT_MEM_PIV THEN
  ASM_SIMP_TAC[C_MEM_EQV; C_IS_TY; C_EQV_MEM_PROP]);;
let () = Printf.printf "[EQ MODEL] C_EQRECV_MEM\n%!";;
let C_EQRECV_MEM = prove
 (`!C u v. SetTheoryCore (C:A set_core) ==> c_mem C (c_eqRecV C u v) (c_eqRecType C u v)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_eqRecV; c_eqRecType] THEN
  MATCH_MP_TAC C_LAMV_MEM THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN MATCH_MP_TAC C_LAMV_MEM THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN MATCH_MP_TAC C_LAMV_MEM THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `motive:A` THEN DISCH_TAC THEN MATCH_MP_TAC C_LAMV_MEM THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `r:A` THEN DISCH_TAC THEN MATCH_MP_TAC C_LAMV_MEM THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN MATCH_MP_TAC C_LAMV_MEM THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `h:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `y:A = x /\ h = c_pt (C:A set_core)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[C_MEM_EQV]; ASM_REWRITE_TAC[]];
    X_GEN_TAC `h:A` THEN DISCH_TAC THEN MATCH_MP_TAC C_IS_TY_OF_MEM_TYU THEN
    EXISTS_TAC `v:num` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC C_EQMOTIVE_APPLY THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `x:A`] THEN ASM_REWRITE_TAC[]]);;
let C_EQRECV_APP = prove
 (`!C u v a x motive r y h. SetTheoryCore (C:A set_core) /\
    c_mem C a (c_tyU C u) /\ c_mem C x a /\ c_mem C motive (c_eqMotiveSpace C v a x) /\
    c_mem C r (c_app C (c_app C motive x) (c_pt C)) /\ c_mem C y a /\ c_mem C h (c_eqv C x y)
    ==> c_app C (c_app C (c_app C (c_app C (c_app C (c_app C (c_eqRecV C u v) a) x) motive) r) y) h = r`,
  SIMP_TAC[c_eqRecV; C_APP_LAMV]);;
let eq_model_theorems = ["C_EQMOTIVE_APPLY",C_EQMOTIVE_APPLY; "C_EQV_MEM",C_EQV_MEM;
  "C_EQV_APP",C_EQV_APP; "C_EQREFLV_MEM",C_EQREFLV_MEM; "C_EQRECV_MEM",C_EQRECV_MEM;
  "C_EQRECV_APP",C_EQRECV_APP];;
let () = List.iter (fun (name,th) -> assert(hyp th = []); Printf.printf "[EQ MODEL VERIFIED] %s\n%!" name) eq_model_theorems;;
