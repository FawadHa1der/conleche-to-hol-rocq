(* Natural-number value towers from ConLeche/SetModel/Value.lean, using
   the primitive-derived omega, value-read abstraction and recursion. *)

let C_PT_NOT_MEM_OMEGA = prove
 (`!C. SetTheoryCore (C:A set_core) ==> ~(c_mem C (c_pt C) (c_omega C))`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `?k. c_pt (C:A set_core) = c_vnat C k` STRIP_ASSUME_TAC THENL
  [ASM_MESON_TAC[C_MEM_OMEGA_IFF]; ALL_TAC] THEN
  MP_TAC (SPEC `k:num` num_CASES) THEN
  DISCH_THEN (DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC)) THENL
  [ASM_MESON_TAC[c_vnat; C_PT_NE_EMPTY];
   SUBGOAL_THEN `c_mem (C:A set_core) (c_empty C) (c_vnat C (SUC j))` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM (CONJUNCT1 c_vnat)] THEN
    MATCH_MP_TAC C_VNAT_MEM_LT THEN ASM_REWRITE_TAC[LT_0];
    ASM_MESON_TAC[C_MEM_PT; C_EMPTY_MEM_PTTAG; C_NOT_MEM_EMPTY]]]);;

let C_STRICT_OMEGA = prove
 (`!C. SetTheoryCore (C:A set_core) ==> c_strict C (c_omega C)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[C_STRICT] THEN CONJ_TAC THENL
  [MATCH_MP_TAC (ISPECL [`C:A set_core`; `c_omega (C:A set_core)`;
    `c_empty (C:A set_core)`; `c_vsucc (C:A set_core) (c_empty C)`] C_NE_PT_OF_TWO) THEN
   ASM_MESON_TAC[C_EMPTY_MEM_OMEGA; C_VSUCC_MEM_OMEGA; C_VSUCC_NE_EMPTY];
   ASM_MESON_TAC[C_PT_NOT_MEM_OMEGA]]);;
let C_IS_TY_OMEGA = prove
 (`!C. SetTheoryCore (C:A set_core) ==> c_isTy C (c_omega C)`,
  SIMP_TAC[C_IS_TY; C_STRICT_OMEGA]);;
let C_OMEGA_MEM_TG = prove
 (`!C n. SetTheoryCore (C:A set_core) /\ ~(n = 0) ==> c_mem C (c_omega C) (c_tg C n)`,
  GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN REWRITE_TAC[c_tg] THEN MATCH_MP_TAC C_OMEGA_MEM_UNIVERSE THEN
  ASM_SIMP_TAC[C_CHAIN_TG] THEN
  MATCH_MP_TAC (SPECL [`SUC (SUC n)`; `1`]
    (MATCH_MP C_CHAIN_MEM_LT (ASSUME `SetTheoryCore (C:A set_core)`))) THEN
  REWRITE_TAC[GSYM (NUM_REDUCE_CONV `SUC 0`); LT_SUC; LT_0]);;
let C_OMEGA_MEM_TYU = prove
 (`!C n. SetTheoryCore (C:A set_core) /\ ~(n = 0) ==> c_mem C (c_omega C) (c_tyU C n)`,
  SIMP_TAC[C_MEM_TYU; C_OMEGA_MEM_TG; C_IS_TY_OMEGA]);;
let C_IS_TY_PIV = prove
 (`!C a b. SetTheoryCore (C:A set_core) ==> c_isTy C (c_piV C a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_piV; c_piR] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[C_IS_TY; C_TRUTHVAL_IN_PROP; C_STRICT_PISET]);;
let C_IS_TY_OF_MEM_TYU = prove
 (`!C u a. SetTheoryCore (C:A set_core) /\ c_mem C a (c_tyU C u) ==> c_isTy C a`,
  MESON_TAC[C_MEM_TYU]);;

let c_natSuccV = new_definition
 `c_natSuccV (C:A set_core) = c_lamV C (c_omega C) (c_vsucc C)`;;
let C_NATSUCCV_APP = prove
 (`!C n. SetTheoryCore (C:A set_core) /\ c_mem C n (c_omega C)
    ==> c_app C (c_natSuccV C) n = c_vsucc C n`,
  SIMP_TAC[c_natSuccV; C_APP_LAMV]);;
let C_NATSUCCV_MEM = prove
 (`!C. SetTheoryCore (C:A set_core)
    ==> c_mem C (c_natSuccV C) (c_piV C (c_omega C) (\n. c_omega C))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_natSuccV] THEN
  MATCH_MP_TAC C_LAMV_MEM THEN ASM_SIMP_TAC[C_VSUCC_MEM_OMEGA; C_IS_TY_OMEGA]);;

let c_natMotiveSpace = new_definition
 `c_natMotiveSpace (C:A set_core) u = c_piV C (c_omega C) (\n. c_tyU C u)`;;
let c_natStepSpace = new_definition
 `c_natStepSpace (C:A set_core) motive = c_piV C (c_omega C)
    (\n. c_piV C (c_app C motive n) (\ih. c_app C motive (c_vsucc C n)))`;;
let c_natRecV = new_definition
 `c_natRecV (C:A set_core) u = c_lamV C (c_natMotiveSpace C u) (\motive.
    c_lamV C (c_app C motive (c_empty C)) (\z.
      c_lamV C (c_natStepSpace C motive) (\s.
        c_lamV C (c_omega C) (\n. c_natrec C z s n))))`;;
let c_natRecType = new_definition
 `c_natRecType (C:A set_core) u = c_piV C (c_natMotiveSpace C u) (\motive.
    c_piV C (c_app C motive (c_empty C)) (\z.
      c_piV C (c_natStepSpace C motive) (\s.
        c_piV C (c_omega C) (\n. c_app C motive n))))`;;

let C_NATMOTIVE_APPLY = prove
 (`!C u motive n. SetTheoryCore (C:A set_core) /\
    c_mem C motive (c_natMotiveSpace C u) /\ c_mem C n (c_omega C)
    ==> c_mem C (c_app C motive n) (c_tyU C u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c_natMotiveSpace] THEN STRIP_TAC THEN
  MATCH_MP_TAC (BETA_RULE (ISPECL [`C:A set_core`; `c_omega (C:A set_core)`;
    `\n:A. c_tyU (C:A set_core) u`; `motive:A`; `n:A`] C_APP_MEM_PIV)) THEN
  ASM_REWRITE_TAC[]);;
let C_NATSTEP_APPLY = prove
 (`!C motive s n ih. SetTheoryCore (C:A set_core) /\
    c_mem C s (c_natStepSpace C motive) /\ c_mem C n (c_omega C) /\
    c_mem C ih (c_app C motive n)
    ==> c_mem C (c_app C (c_app C s n) ih) (c_app C motive (c_vsucc C n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c_natStepSpace] THEN STRIP_TAC THEN
  MATCH_MP_TAC (BETA_RULE (ISPECL [`C:A set_core`; `c_app (C:A set_core) motive n`;
    `\ih:A. c_app (C:A set_core) motive (c_vsucc C n)`; `c_app (C:A set_core) s n`;
    `ih:A`] C_APP_MEM_PIV)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC (BETA_RULE (ISPECL [`C:A set_core`; `c_omega (C:A set_core)`;
    `\n:A. c_piV (C:A set_core) (c_app C motive n) (\ih. c_app C motive (c_vsucc C n))`;
    `s:A`; `n:A`] C_APP_MEM_PIV)) THEN ASM_REWRITE_TAC[]);;
let C_NATRECV_MEM_FIBRE = prove
 (`!C motive z s n. SetTheoryCore (C:A set_core) /\
    c_mem C z (c_app C motive (c_empty C)) /\ c_mem C s (c_natStepSpace C motive) /\
    c_mem C n (c_omega C) ==> c_mem C (c_natrec C z s n) (c_app C motive n)`,
  MESON_TAC[C_NATREC_TYPED; C_NATSTEP_APPLY]);;
let C_NATRECV_APP = prove
 (`!C u motive z s n. SetTheoryCore (C:A set_core) /\
    c_mem C motive (c_natMotiveSpace C u) /\ c_mem C z (c_app C motive (c_empty C)) /\
    c_mem C s (c_natStepSpace C motive) /\ c_mem C n (c_omega C)
    ==> c_app C (c_app C (c_app C (c_app C (c_natRecV C u) motive) z) s) n = c_natrec C z s n`,
  SIMP_TAC[c_natRecV; C_APP_LAMV]);;
let C_NATRECV_MEM = prove
 (`!C u. SetTheoryCore (C:A set_core) ==> c_mem C (c_natRecV C u) (c_natRecType C u)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_natRecV; c_natRecType] THEN
  MATCH_MP_TAC C_LAMV_MEM THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `motive:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC C_LAMV_MEM THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `z:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC C_LAMV_MEM THEN ASM_SIMP_TAC[C_IS_TY_PIV] THEN
  X_GEN_TAC `s:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC C_LAMV_MEM THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
  [ASM_MESON_TAC[C_NATRECV_MEM_FIBRE];
   ASM_MESON_TAC[C_IS_TY_OF_MEM_TYU; C_NATMOTIVE_APPLY]]);;
let C_NATRECV_ZERO = prove
 (`!C u motive z s. SetTheoryCore (C:A set_core) /\
    c_mem C motive (c_natMotiveSpace C u) /\ c_mem C z (c_app C motive (c_empty C)) /\
    c_mem C s (c_natStepSpace C motive)
    ==> c_app C (c_app C (c_app C (c_app C (c_natRecV C u) motive) z) s) (c_empty C) = z`,
  SIMP_TAC[C_NATRECV_APP; C_EMPTY_MEM_OMEGA; C_NATREC_EMPTY]);;
let C_NATRECV_SUCC = prove
 (`!C u motive z s n. SetTheoryCore (C:A set_core) /\
    c_mem C motive (c_natMotiveSpace C u) /\ c_mem C z (c_app C motive (c_empty C)) /\
    c_mem C s (c_natStepSpace C motive) /\ c_mem C n (c_omega C)
    ==> c_app C (c_app C (c_app C (c_app C (c_natRecV C u) motive) z) s) (c_app C (c_natSuccV C) n) =
        c_app C (c_app C s n) (c_app C (c_app C (c_app C (c_app C (c_natRecV C u) motive) z) s) n)`,
  SIMP_TAC[C_NATSUCCV_APP; C_NATRECV_APP; C_VSUCC_MEM_OMEGA; C_NATREC_VSUCC]);;

let nat_value_theorems = [
  "C_PT_NOT_MEM_OMEGA",C_PT_NOT_MEM_OMEGA; "C_STRICT_OMEGA",C_STRICT_OMEGA;
  "C_IS_TY_OMEGA",C_IS_TY_OMEGA; "C_OMEGA_MEM_TG",C_OMEGA_MEM_TG;
  "C_OMEGA_MEM_TYU",C_OMEGA_MEM_TYU; "C_IS_TY_PIV",C_IS_TY_PIV;
  "C_IS_TY_OF_MEM_TYU",C_IS_TY_OF_MEM_TYU;
  "C_NATSUCCV_APP",C_NATSUCCV_APP; "C_NATSUCCV_MEM",C_NATSUCCV_MEM;
  "C_NATMOTIVE_APPLY",C_NATMOTIVE_APPLY; "C_NATSTEP_APPLY",C_NATSTEP_APPLY;
  "C_NATRECV_MEM_FIBRE",C_NATRECV_MEM_FIBRE; "C_NATRECV_APP",C_NATRECV_APP;
  "C_NATRECV_MEM",C_NATRECV_MEM; "C_NATRECV_ZERO",C_NATRECV_ZERO;
  "C_NATRECV_SUCC",C_NATRECV_SUCC
];;
let () = List.iter (fun (name,th) -> assert(hyp th = []);
  Printf.printf "[NAT VERIFIED] %s: %s\n%!" name (string_of_thm th)) nat_value_theorems;;
