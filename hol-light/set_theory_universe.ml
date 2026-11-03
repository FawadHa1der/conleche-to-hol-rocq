(* ConLeche/SetTheory/Derive/Universe.lean, at UPSTREAM.lock.json.
   In particular, closure is derived from Tarski's disjunction by the
   diagonal argument; it is not added to the core premise. *)

let C_TG_SUBSET_MEM = prove
 (`!C u a b. c_tg_universe (C:A set_core) u /\ c_mem C a u /\
     (!x. c_mem C x b ==> c_mem C x a) ==> c_mem C b u`,
  REWRITE_TAC[C_TG_UNIVERSE] THEN MESON_TAC[]);;

let C_TG_POWER_MEM = prove
 (`!C u a. SetTheoryCore (C:A set_core) /\ c_tg_universe C u /\ c_mem C a u
    ==> c_mem C (c_power C a) u`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ASSUME `c_tg_universe (C:A set_core) u`) THEN
  REWRITE_TAC[C_TG_UNIVERSE] THEN
  DISCH_THEN (fun th -> MP_TAC (SPEC `a:A` (List.nth (CONJUNCTS th) 2))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (X_CHOOSE_THEN `p:A` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC (ISPECL [`C:A set_core`; `u:A`; `p:A`; `c_power (C:A set_core) a`]
    C_TG_SUBSET_MEM) THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[C_MEM_POWER]);;

let C_TG_SEP_MEM = prove
 (`!C u a p. SetTheoryCore (C:A set_core) /\ c_tg_universe C u /\ c_mem C a u
    ==> c_mem C (c_sep C a p) u`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC (ISPECL [`C:A set_core`; `u:A`; `a:A`; `c_sep (C:A set_core) a p`]
    C_TG_SUBSET_MEM) THEN ASM_SIMP_TAC[C_MEM_SEP]);;

let () = Printf.printf "[UNIVERSE CHECK] C_TG_COVERED_MEM\n%!";;
let C_TG_COVERED_MEM = prove
 (`!C u i s g. SetTheoryCore (C:A set_core) /\ c_tg_universe C u /\
     c_mem C i u /\ (!x. c_mem C x s ==> c_mem C x u) /\
     (!b. c_mem C b s ==> ?x. c_mem C x i /\ g x = b)
    ==> c_mem C s u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (ASSUME `c_tg_universe (C:A set_core) u`) THEN
  REWRITE_TAC[C_TG_UNIVERSE] THEN
  DISCH_THEN (fun th -> MP_TAC (SPEC `s:A` (List.nth (CONJUNCTS th) 3))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (DISJ_CASES_THEN2 MP_TAC ACCEPT_TAC) THEN
  REWRITE_TAC[C_EQUINUMEROUS] THEN
  DISCH_THEN (X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `d = c_sep (C:A set_core) i (\x. ~(c_mem C x ((f:A->A) ((g:A->A) x))))` THEN
  SUBGOAL_THEN `c_mem (C:A set_core) d u` ASSUME_TAC THENL
  [EXPAND_TAC "d" THEN ASM_MESON_TAC[C_TG_SEP_MEM]; ALL_TAC] THEN
  MP_TAC (MATCH_MP (SPEC `d:A` (ASSUME
    `!w:A. c_mem (C:A set_core) w u ==> ?z. c_mem C z s /\ f z = w`))
    (ASSUME `c_mem (C:A set_core) d u`)) THEN
  DISCH_THEN (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  MP_TAC (MATCH_MP (SPEC `b:A` (ASSUME
    `!b:A. c_mem (C:A set_core) b s ==> ?x. c_mem C x i /\ g x = b`))
    (ASSUME `c_mem (C:A set_core) b s`)) THEN
  DISCH_THEN (X_CHOOSE_THEN `j:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
    `c_mem (C:A set_core) j d <=> c_mem C j i /\ ~(c_mem C j ((f:A->A) ((g:A->A) j)))`
    MP_TAC THENL
  [ACCEPT_TAC (REWRITE_RULE
    [ASSUME `c_sep (C:A set_core) i (\x. ~(c_mem C x ((f:A->A) ((g:A->A) x)))) = d`]
    (MATCH_MP (ISPECL [`C:A set_core`; `i:A`;
      `\x:A. ~(c_mem (C:A set_core) x ((f:A->A) ((g:A->A) x)))`; `j:A`] C_MEM_SEP)
      (ASSUME `SetTheoryCore (C:A set_core)`)));
   ASM_MESON_TAC[]]);;

let C_TG_IMAGE_MEM = prove
 (`!C u a f. SetTheoryCore (C:A set_core) /\ c_tg_universe C u /\
     c_mem C a u /\ (!x. c_mem C x a ==> c_mem C (f x) u)
    ==> c_mem C (c_image C f a) u`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC (ISPECL [`C:A set_core`; `u:A`; `a:A`;
    `c_image (C:A set_core) f a`; `f:A->A`] C_TG_COVERED_MEM) THEN
  ASM_SIMP_TAC[C_MEM_IMAGE] THEN ASM_MESON_TAC[]);;

let C_TG_EMPTY_MEM = prove
 (`!C u a. SetTheoryCore (C:A set_core) /\ c_tg_universe C u /\ c_mem C a u
    ==> c_mem C (c_empty C) u`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC (ISPECL [`C:A set_core`; `u:A`; `a:A`; `c_empty (C:A set_core)`]
    C_TG_SUBSET_MEM) THEN ASM_SIMP_TAC[C_NOT_MEM_EMPTY]);;

let () = Printf.printf "[UNIVERSE CHECK] C_TG_PAIR_MEM\n%!";;
let C_TG_PAIR_MEM = prove
 (`!C u a b. SetTheoryCore (C:A set_core) /\ c_tg_universe C u /\
     c_mem C a u /\ c_mem C b u ==> c_mem C (c_pair C a b) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `c_mem (C:A set_core) (c_power C (c_power C (c_empty C))) u`
  ASSUME_TAC THENL
  [ASM_MESON_TAC[C_TG_EMPTY_MEM; C_TG_POWER_MEM]; ALL_TAC] THEN
  MATCH_MP_TAC (ISPECL [`C:A set_core`; `u:A`;
    `c_power (C:A set_core) (c_power C (c_empty C))`; `c_pair (C:A set_core) a b`;
    `\x:A. if x = c_empty (C:A set_core) then (a:A) else (b:A)`] C_TG_COVERED_MEM) THEN
  ASM_SIMP_TAC[C_MEM_PAIR] THEN CONJ_TAC THENL
  [ASM_MESON_TAC[];
   X_GEN_TAC `z:A` THEN DISCH_THEN DISJ_CASES_TAC THENL
   [EXISTS_TAC `c_empty (C:A set_core)` THEN ASM_SIMP_TAC[C_MEM_POWER; C_NOT_MEM_EMPTY];
    EXISTS_TAC `c_power (C:A set_core) (c_empty C)` THEN
    SUBGOAL_THEN `~(c_power (C:A set_core) (c_empty C) = c_empty C)` ASSUME_TAC THENL
    [SUBGOAL_THEN `c_mem (C:A set_core) (c_empty C) (c_power C (c_empty C))` MP_TAC THENL
     [ASM_SIMP_TAC[C_MEM_POWER]; ASM_MESON_TAC[C_NOT_MEM_EMPTY]];
     ASM_SIMP_TAC[C_MEM_POWER]]]]);;

let () = Printf.printf "[UNIVERSE CHECK] C_TG_UNION_MEM\n%!";;
let C_TG_UNION_MEM = prove
 (`!C u s. SetTheoryCore (C:A set_core) /\ c_tg_universe C u /\ c_mem C s u
    ==> c_mem C (c_union C s) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z:A. c_mem (C:A set_core) z (c_union C s) ==> c_mem C z u`
  ASSUME_TAC THENL
  [ASM_SIMP_TAC[C_MEM_UNION] THEN ASM_MESON_TAC[C_TG_TRANS]; ALL_TAC] THEN
  MP_TAC (ASSUME `c_tg_universe (C:A set_core) u`) THEN
  REWRITE_TAC[C_TG_UNIVERSE] THEN
  DISCH_THEN (fun th -> MP_TAC (SPEC `c_union (C:A set_core) s`
    (List.nth (CONJUNCTS th) 3))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (DISJ_CASES_THEN2 MP_TAC ACCEPT_TAC) THEN
  REWRITE_TAC[C_EQUINUMEROUS] THEN
  DISCH_THEN (X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
    `!w:A. c_mem (C:A set_core) w s ==> c_mem C (c_image C f w) u`
  ASSUME_TAC THENL
  [REPEAT STRIP_TAC THEN MATCH_MP_TAC C_TG_IMAGE_MEM THEN
   ASM_MESON_TAC[C_TG_TRANS; C_MEM_UNION]; ALL_TAC] THEN
  SUBGOAL_THEN
    `c_mem (C:A set_core) (c_image C (\w. c_image C f w) s) u`
  ASSUME_TAC THENL
  [MATCH_MP_TAC C_TG_IMAGE_MEM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC (MATCH_MP (SPEC `c_image (C:A set_core) (\w. c_image C f w) s` (ASSUME
    `!w:A. c_mem (C:A set_core) w u ==> ?z. c_mem C z (c_union C s) /\ f z = w`))
    (ASSUME `c_mem (C:A set_core) (c_image C (\w. c_image C f w) s) u`)) THEN
  DISCH_THEN (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?w:A. c_mem (C:A set_core) w s /\ c_mem C x w` MP_TAC THENL
  [ASM_MESON_TAC[C_MEM_UNION];
   DISCH_THEN (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
   MP_TAC (ISPECL [`C:A set_core`; `c_image (C:A set_core) (\w. c_image C f w) s`;
                   `c_image (C:A set_core) f w`] C_NO_TWO_CYCLE) THEN
   ASM_MESON_TAC[C_MEM_IMAGE]]);;

let C_TG_SING_MEM = prove
 (`!C u a. SetTheoryCore (C:A set_core) /\ c_tg_universe C u /\ c_mem C a u
    ==> c_mem C (c_sing C a) u`,
  REWRITE_TAC[c_sing] THEN MESON_TAC[C_TG_PAIR_MEM]);;

let C_TG_KPAIR_MEM = prove
 (`!C u a b. SetTheoryCore (C:A set_core) /\ c_tg_universe C u /\
     c_mem C a u /\ c_mem C b u ==> c_mem C (c_kpair C a b) u`,
  REWRITE_TAC[c_kpair] THEN MESON_TAC[C_TG_PAIR_MEM; C_TG_SING_MEM]);;

let () = Printf.printf "[UNIVERSE CHECK] C_TG_SIGMA_PAIRS_MEM\n%!";;
let C_TG_SIGMA_PAIRS_MEM = prove
 (`!C u a b. SetTheoryCore (C:A set_core) /\ c_tg_universe C u /\
     c_mem C a u /\ (!x. c_mem C x a ==> c_mem C (b x) u)
    ==> c_mem C (c_sigmaPairs C a b) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_sigmaPairs] THEN
  MATCH_MP_TAC C_TG_UNION_MEM THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC C_TG_IMAGE_MEM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC C_TG_IMAGE_MEM THEN ASM_SIMP_TAC[] THEN
  ASM_MESON_TAC[C_TG_KPAIR_MEM; C_TG_TRANS]);;

let C_TG_PISET_MEM = prove
 (`!C u a b. SetTheoryCore (C:A set_core) /\ c_tg_universe C u /\
     c_mem C a u /\ (!x. c_mem C x a ==> c_mem C (b x) u)
    ==> c_mem C (c_piSet C a b) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_piSet] THEN
  MATCH_MP_TAC C_TG_SEP_MEM THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC C_TG_POWER_MEM THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC C_TG_SIGMA_PAIRS_MEM THEN ASM_REWRITE_TAC[]);;

let () = Printf.printf "[UNIVERSE CHECK] C_CHAIN_MEM_LT\n%!";;
let C_CHAIN_MEM_LT = prove
 (`!C. SetTheoryCore (C:A set_core) ==> !n m. m < n ==> c_mem C (c_chain C m) (c_chain C n)`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[LT];
   X_GEN_TAC `m:num` THEN REWRITE_TAC[LT] THEN
   DISCH_THEN (DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THEN
   ASM_MESON_TAC[C_CHAIN_MEM; C_CHAIN_TG; C_TG_TRANS]]);;

let () = Printf.printf "[UNIVERSE CHECK] C_TG_PT_MEM\n%!";;
let C_TG_PT_MEM = prove
 (`!C u a. SetTheoryCore (C:A set_core) /\ c_tg_universe C u /\ c_mem C a u
    ==> c_mem C (c_pt C) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `c_mem (C:A set_core) (c_empty C) u` ASSUME_TAC THENL
  [ASM_MESON_TAC[C_TG_EMPTY_MEM]; ALL_TAC] THEN
  REWRITE_TAC[c_pt; c_ptTag] THEN
  MATCH_MP_TAC C_TG_SING_MEM THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC C_TG_PAIR_MEM THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC C_TG_SING_MEM THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC C_TG_SING_MEM THEN ASM_REWRITE_TAC[]);;

let C_TG_PROP_MEM = prove
 (`!C u a. SetTheoryCore (C:A set_core) /\ c_tg_universe C u /\ c_mem C a u
    ==> c_mem C (c_prop C) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_prop; c_unit] THEN
  MATCH_MP_TAC C_TG_POWER_MEM THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC C_TG_SING_MEM THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[C_TG_PT_MEM]);;

(* The raw tower is separate from the type universe. In particular,
   level zero is Prop, and transitivity is asserted only above zero. *)
let c_tg = new_recursive_definition num_RECURSION
 `(c_tg (C:A set_core) 0 = c_prop C) /\
  (!n. c_tg C (SUC n) = c_chain C (SUC (SUC n)))`;;

let C_TG_POS = prove
 (`!C n. SetTheoryCore (C:A set_core) /\ ~(n = 0) ==> c_tg_universe C (c_tg C n)`,
  GEN_TAC THEN INDUCT_TAC THEN SIMP_TAC[c_tg; C_CHAIN_TG]);;

let () = Printf.printf "[UNIVERSE CHECK] C_TG_MEM_SUCC\n%!";;
let C_TG_MEM_SUCC = prove
 (`!C n. SetTheoryCore (C:A set_core) ==> c_mem C (c_tg C n) (c_tg C (SUC n))`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[c_tg] THENL
  [DISCH_TAC THEN
   MATCH_MP_TAC (ISPECL [`C:A set_core`; `c_chain (C:A set_core) (SUC (SUC 0))`;
     `c_chain (C:A set_core) (SUC 0)`; `c_prop (C:A set_core)`] C_TG_TRANS) THEN
   ASM_SIMP_TAC[C_CHAIN_TG; C_CHAIN_MEM] THEN
   MATCH_MP_TAC (ISPECL [`C:A set_core`; `c_chain (C:A set_core) (SUC 0)`;
     `c_chain (C:A set_core) 0`] C_TG_PROP_MEM) THEN ASM_SIMP_TAC[C_CHAIN_TG; C_CHAIN_MEM];
   SIMP_TAC[C_CHAIN_MEM]]);;

let C_TG_SUBSET_SUCC = prove
 (`!C n x. SetTheoryCore (C:A set_core) /\ c_mem C x (c_tg C n)
    ==> c_mem C x (c_tg C (SUC n))`,
  MESON_TAC[C_TG_MEM_SUCC; C_TG_POS; C_TG_TRANS; NOT_SUC]);;

let () = Printf.printf "[UNIVERSE CHECK] C_TG_MONO\n%!";;
let C_TG_MONO = prove
 (`!C. SetTheoryCore (C:A set_core) ==> !n m x.
     m <= n /\ c_mem C x (c_tg C m) ==> c_mem C x (c_tg C n)`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[LE] THEN MESON_TAC[];
   REWRITE_TAC[LE] THEN
   ASM_MESON_TAC[C_TG_SUBSET_SUCC]]);;

let C_EMPTY_MEM_TG = prove
 (`!C n. SetTheoryCore (C:A set_core) ==> c_mem C (c_empty C) (c_tg C n)`,
  GEN_TAC THEN INDUCT_TAC THENL
  [SIMP_TAC[c_tg; C_MEM_PROP; C_NOT_MEM_EMPTY];
   ASM_MESON_TAC[C_TG_SUBSET_SUCC]]);;

let C_UNIT_MEM_TG = prove
 (`!C n. SetTheoryCore (C:A set_core) ==> c_mem C (c_unit C) (c_tg C n)`,
  GEN_TAC THEN INDUCT_TAC THENL
  [SIMP_TAC[c_tg; C_MEM_PROP; c_unit; C_MEM_SING];
   ASM_MESON_TAC[C_TG_SUBSET_SUCC]]);;

let () =
  assert (List.length (axioms ()) = 3);
  List.iter (fun (n,th) -> assert (hyp th = []);
    Printf.printf "[UNIVERSE VERIFIED] %s: %s\n%!" n (string_of_thm th))
    ["C_TG_COVERED_MEM",C_TG_COVERED_MEM;
     "C_TG_IMAGE_MEM",C_TG_IMAGE_MEM;
     "C_TG_PAIR_MEM",C_TG_PAIR_MEM;
     "C_TG_UNION_MEM",C_TG_UNION_MEM;
     "C_TG_PISET_MEM",C_TG_PISET_MEM;
     "C_TG_MEM_SUCC",C_TG_MEM_SUCC;
     "C_TG_MONO",C_TG_MONO];;
