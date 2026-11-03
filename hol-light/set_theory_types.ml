(* ConLeche/SetTheory/Derive/{TypeU,Univ}.lean, pinned by UPSTREAM.lock.json.
   A sort denotes tyU, not the transitive raw tower tg. *)

let C_STRICT = new_definition
 `c_strict (C:A set_core) x <=> ~(x = c_pt C) /\ ~(c_mem C (c_pt C) x)`;;
let C_IS_TY = new_definition
 `c_isTy (C:A set_core) x <=> c_mem C x (c_prop C) \/ c_strict C x`;;

let C_EMPTY_MEM_PROP = prove
 (`!C. SetTheoryCore (C:A set_core) ==> c_mem C (c_empty C) (c_prop C)`,
  SIMP_TAC[C_MEM_PROP; C_NOT_MEM_EMPTY]);;
let C_UNIT_MEM_PROP = prove
 (`!C. SetTheoryCore (C:A set_core) ==> c_mem C (c_unit C) (c_prop C)`,
  SIMP_TAC[C_MEM_PROP; c_unit; C_MEM_SING]);;
let C_UNIT_NE_EMPTY = prove
 (`!C. SetTheoryCore (C:A set_core) ==> ~(c_unit C = c_empty C)`,
  REWRITE_TAC[c_unit] THEN MESON_TAC[C_MEM_SING; C_NOT_MEM_EMPTY]);;
let C_NE_PT_OF_TWO = prove
 (`!C x a b. SetTheoryCore (C:A set_core) /\ c_mem C a x /\ c_mem C b x /\ ~(a = b)
    ==> ~(x = c_pt C)`,
  MESON_TAC[C_PT_SUBSINGLETON]);;
let C_STRICT_EMPTY = prove
 (`!C. SetTheoryCore (C:A set_core) ==> c_strict C (c_empty C)`,
  REWRITE_TAC[C_STRICT] THEN MESON_TAC[C_PT_NE_EMPTY; C_NOT_MEM_EMPTY]);;
let C_STRICT_PROP = prove
 (`!C. SetTheoryCore (C:A set_core) ==> c_strict C (c_prop C)`,
  REWRITE_TAC[C_STRICT] THEN
  MESON_TAC[C_NE_PT_OF_TWO; C_UNIT_MEM_PROP; C_EMPTY_MEM_PROP;
            C_UNIT_NE_EMPTY; C_PT_NOT_MEM_PROP]);;
let C_IS_TY_NE_PT = prove
 (`!C x. SetTheoryCore (C:A set_core) /\ c_isTy C x ==> ~(x = c_pt C)`,
  REWRITE_TAC[C_IS_TY; C_STRICT] THEN MESON_TAC[C_PT_NOT_MEM_PROP]);;

let () = Printf.printf "[TYPE CHECK] C_STRICT_PISET\n%!";;
let C_STRICT_PISET = prove
 (`!C a b. SetTheoryCore (C:A set_core) ==> c_strict C (c_piSet C a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[C_STRICT] THEN CONJ_TAC THENL
  [DISCH_TAC THEN
   SUBGOAL_THEN `c_mem (C:A set_core) (c_ptTag C) (c_piSet C a b)` ASSUME_TAC THENL
   [ASM_MESON_TAC[C_PT_INHABITED]; ALL_TAC] THEN
   SUBGOAL_THEN `c_graph (C:A set_core) (\x. c_app C (c_ptTag C) x) a = c_ptTag C`
     ASSUME_TAC THENL
   [MATCH_MP_TAC (ISPECL [`C:A set_core`; `a:A`; `b:A->A`; `c_ptTag (C:A set_core)`]
      C_GRAPH_APP_EQ) THEN ASM_REWRITE_TAC[];
    MP_TAC (ISPECL [`C:A set_core`; `\x:A. c_app (C:A set_core) (c_ptTag C) x`; `a:A`]
      C_GRAPH_NOT_MEM_PT) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[C_PT_INHABITED]];
   ASM_MESON_TAC[C_NE_PT_OF_MEM_PISET]]);;

let c_tyU = new_definition
 `c_tyU (C:A set_core) n = if n = 0 then c_tg C 0 else c_sep C (c_tg C n) (c_isTy C)`;;
let c_strictU = new_definition
 `c_strictU (C:A set_core) n = if n = 0 then c_tg C 0 else c_sep C (c_tg C n) (c_strict C)`;;
let c_univ = new_definition `c_univ (C:A set_core) n = c_tyU C n`;;

let C_TYU_ZERO = prove
 (`!C:A set_core. c_tyU C 0 = c_prop C`, REWRITE_TAC[c_tyU; c_tg]);;
let C_MEM_TYU = prove
 (`!C n x. SetTheoryCore (C:A set_core)
    ==> (c_mem C x (c_tyU C n) <=> c_mem C x (c_tg C n) /\ c_isTy C x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_tyU] THEN COND_CASES_TAC THENL
  [ASM_REWRITE_TAC[c_tg; C_IS_TY] THEN MESON_TAC[];
   ASM_SIMP_TAC[C_MEM_SEP]]);;
let C_MEM_STRICTU_POS = prove
 (`!C n x. SetTheoryCore (C:A set_core) /\ ~(n = 0)
    ==> (c_mem C x (c_strictU C n) <=> c_mem C x (c_tg C n) /\ c_strict C x)`,
  SIMP_TAC[c_strictU; C_MEM_SEP]);;
let C_STRICTU_SUBSET_TYU = prove
 (`!C n x. SetTheoryCore (C:A set_core) /\ c_mem C x (c_strictU C n)
    ==> c_mem C x (c_tyU C n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (ASSUME `c_mem (C:A set_core) x (c_strictU C n)`) THEN
  REWRITE_TAC[c_strictU; c_tyU] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[C_MEM_SEP; C_IS_TY] THEN MESON_TAC[]);;

let C_TYU_MONO = prove
 (`!C n m x. SetTheoryCore (C:A set_core) /\ m <= n /\ c_mem C x (c_tyU C m)
    ==> c_mem C x (c_tyU C n)`,
  MESON_TAC[C_MEM_TYU; C_TG_MONO]);;
let C_PROP_SUBSET_TYU = prove
 (`!C n x. SetTheoryCore (C:A set_core) /\ c_mem C x (c_prop C)
    ==> c_mem C x (c_tyU C n)`,
  MESON_TAC[C_TYU_MONO; C_TYU_ZERO; LE_0]);;

let () = Printf.printf "[TYPE CHECK] C_STRICT_TYU\n%!";;
let C_STRICT_TYU = prove
 (`!C n. SetTheoryCore (C:A set_core) ==> c_strict C (c_tyU C n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[C_STRICT] THEN CONJ_TAC THENL
  [MATCH_MP_TAC (ISPECL [`C:A set_core`; `c_tyU (C:A set_core) n`;
      `c_unit (C:A set_core)`; `c_empty (C:A set_core)`] C_NE_PT_OF_TWO) THEN
   ASM_MESON_TAC[C_PROP_SUBSET_TYU; C_UNIT_MEM_PROP; C_EMPTY_MEM_PROP; C_UNIT_NE_EMPTY];
   ASM_MESON_TAC[C_MEM_TYU; C_IS_TY_NE_PT]]);;

let C_TYU_MEM_TG_SUCC = prove
 (`!C n. SetTheoryCore (C:A set_core) ==> c_mem C (c_tyU C n) (c_tg C (SUC n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_tyU] THEN COND_CASES_TAC THENL
  [ASM_MESON_TAC[C_TG_MEM_SUCC];
   MATCH_MP_TAC C_TG_SEP_MEM THEN ASM_MESON_TAC[C_TG_POS; NOT_SUC; C_TG_MEM_SUCC]]);;
let C_TYU_MEM_SUCC = prove
 (`!C n. SetTheoryCore (C:A set_core) ==> c_mem C (c_tyU C n) (c_tyU C (SUC n))`,
  SIMP_TAC[C_MEM_TYU; C_IS_TY; C_TYU_MEM_TG_SUCC; C_STRICT_TYU]);;

(* This regression theorem rules out the legacy transitivity premise at
   EVERY level of the type universe, not just at Prop. *)
let () = Printf.printf "[TYPE CHECK] C_TYU_NOT_TRANSITIVE\n%!";;
let C_TYU_NOT_TRANSITIVE = prove
 (`!C n. SetTheoryCore (C:A set_core)
    ==> ~(!x y. c_mem C x y /\ c_mem C y (c_tyU C n) ==> c_mem C x (c_tyU C n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `c_mem (C:A set_core) (c_unit C) (c_tyU C n)` ASSUME_TAC THENL
  [ASM_MESON_TAC[C_PROP_SUBSET_TYU; C_UNIT_MEM_PROP];
   ASM_MESON_TAC[C_STRICT_TYU; C_STRICT; c_unit; C_MEM_SING]]);;

let C_PISET_MEM_TYU = prove
 (`!C n a b. SetTheoryCore (C:A set_core) /\ ~(n = 0) /\
     c_mem C a (c_tyU C n) /\ (!x. c_mem C x a ==> c_mem C (b x) (c_tyU C n))
    ==> c_mem C (c_piSet C a b) (c_tyU C n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[C_MEM_TYU; C_IS_TY; C_STRICT_PISET] THEN
  MATCH_MP_TAC C_TG_PISET_MEM THEN ASM_MESON_TAC[C_MEM_TYU; C_TG_POS]);;

let () =
  assert (List.length (axioms ()) = 3);
  List.iter (fun (n,th) -> assert (hyp th = []);
    Printf.printf "[TYPE VERIFIED] %s: %s\n%!" n (string_of_thm th))
    ["C_STRICT_PISET",C_STRICT_PISET; "C_MEM_TYU",C_MEM_TYU;
     "C_TYU_MONO",C_TYU_MONO; "C_TYU_MEM_SUCC",C_TYU_MEM_SUCC;
     "C_TYU_NOT_TRANSITIVE",C_TYU_NOT_TRANSITIVE; "C_PISET_MEM_TYU",C_PISET_MEM_TYU];;
