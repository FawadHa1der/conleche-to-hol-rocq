(* Infinity and recursion from Derive/{Omega,Natrec}.lean at UPSTREAM.lock.json.
   These operators still need to replace the checker's placeholder Nat block. *)
let c_vsucc = new_definition
 `c_vsucc (C:A set_core) n = c_union C (c_pair C n (c_sing C n))`;;
let () = Printf.printf "[OMEGA CHECK] C_MEM_VSUCC\n%!";;
let C_MEM_VSUCC = prove
 (`!C z n. SetTheoryCore (C:A set_core)
    ==> (c_mem C z (c_vsucc C n) <=> c_mem C z n \/ z = n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[c_vsucc; C_MEM_UNION; C_MEM_PAIR] THEN
  ASM_MESON_TAC[C_MEM_SING]);;
let () = Printf.printf "[OMEGA CHECK] C_SELF_MEM_VSUCC\n%!";;
let C_SELF_MEM_VSUCC = prove
 (`!C n. SetTheoryCore (C:A set_core) ==> c_mem C n (c_vsucc C n)`,
  SIMP_TAC[C_MEM_VSUCC]);;
let () = Printf.printf "[OMEGA CHECK] C_VSUCC_NE_EMPTY\n%!";;
let C_VSUCC_NE_EMPTY = prove
 (`!C n. SetTheoryCore (C:A set_core) ==> ~(c_vsucc C n = c_empty C)`,
  MESON_TAC[C_SELF_MEM_VSUCC; C_NOT_MEM_EMPTY]);;
let c_inductive = new_definition
 `c_inductive (C:A set_core) i <=> c_mem C (c_empty C) i /\
    (!n. c_mem C n i ==> c_mem C (c_vsucc C n) i)`;;
let () = Printf.printf "[OMEGA CHECK] C_TG_INDUCTIVE\n%!";;
let C_TG_INDUCTIVE = prove
 (`!C u a. SetTheoryCore (C:A set_core) /\ c_tg_universe C u /\ c_mem C a u
    ==> c_inductive C u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_inductive] THEN CONJ_TAC THENL
  [ASM_MESON_TAC[C_TG_EMPTY_MEM];
   X_GEN_TAC `n:A` THEN DISCH_TAC THEN REWRITE_TAC[c_vsucc] THEN
   MATCH_MP_TAC C_TG_UNION_MEM THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC C_TG_PAIR_MEM THEN ASM_REWRITE_TAC[] THEN
   ASM_SIMP_TAC[C_TG_SING_MEM]]);;
let () = Printf.printf "[OMEGA CHECK] C_CHAIN_ONE_INDUCTIVE\n%!";;
let C_CHAIN_ONE_INDUCTIVE = prove
 (`!C. SetTheoryCore (C:A set_core) ==> c_inductive C (c_chain C 1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC C_TG_INDUCTIVE THEN
  EXISTS_TAC `c_chain (C:A set_core) 0` THEN
  ASM_SIMP_TAC[C_CHAIN_TG; GSYM (NUM_REDUCE_CONV `SUC 0`); C_CHAIN_MEM]);;
let c_omega = new_definition
 `c_omega (C:A set_core) = c_sep C (c_chain C 1)
    (\n. !i. c_inductive C i ==> c_mem C n i)`;;
let () = Printf.printf "[OMEGA CHECK] C_MEM_OMEGA\n%!";;
let C_MEM_OMEGA = prove
 (`!C n. SetTheoryCore (C:A set_core)
    ==> (c_mem C n (c_omega C) <=> !i. c_inductive C i ==> c_mem C n i)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[c_omega; C_MEM_SEP] THEN
  ASM_MESON_TAC[C_CHAIN_ONE_INDUCTIVE]);;
let () = Printf.printf "[OMEGA CHECK] C_OMEGA_INDUCTIVE\n%!";;
let C_OMEGA_INDUCTIVE = prove
 (`!C. SetTheoryCore (C:A set_core) ==> c_inductive C (c_omega C)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c_inductive] THEN
  ASM_SIMP_TAC[C_MEM_OMEGA] THEN REWRITE_TAC[c_inductive] THEN MESON_TAC[]);;
let () = Printf.printf "[OMEGA CHECK] C_EMPTY_MEM_OMEGA\n%!";;
let C_EMPTY_MEM_OMEGA = prove
 (`!C. SetTheoryCore (C:A set_core) ==> c_mem C (c_empty C) (c_omega C)`,
  MESON_TAC[C_OMEGA_INDUCTIVE; c_inductive]);;
let () = Printf.printf "[OMEGA CHECK] C_VSUCC_MEM_OMEGA\n%!";;
let C_VSUCC_MEM_OMEGA = prove
 (`!C n. SetTheoryCore (C:A set_core) /\ c_mem C n (c_omega C)
    ==> c_mem C (c_vsucc C n) (c_omega C)`,
  MESON_TAC[C_OMEGA_INDUCTIVE; c_inductive]);;
let c_vnat = new_recursive_definition num_RECURSION
 `(c_vnat (C:A set_core) 0 = c_empty C) /\
  (!n. c_vnat C (SUC n) = c_vsucc C (c_vnat C n))`;;
let () = Printf.printf "[OMEGA CHECK] C_VNAT_MEM_OMEGA\n%!";;
let C_VNAT_MEM_OMEGA = prove
 (`!C n. SetTheoryCore (C:A set_core) ==> c_mem C (c_vnat C n) (c_omega C)`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[c_vnat; C_EMPTY_MEM_OMEGA; C_VSUCC_MEM_OMEGA]);;
let () = Printf.printf "[OMEGA CHECK] C_MEM_OMEGA_IFF\n%!";;
let C_MEM_OMEGA_IFF = prove
 (`!C n. SetTheoryCore (C:A set_core)
    ==> (c_mem C n (c_omega C) <=> ?k. n = c_vnat C k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
  [DISCH_TAC THEN
   SUBGOAL_THEN `c_inductive (C:A set_core)
     (c_sep C (c_omega C) (\x. ?k. x = c_vnat C k))` ASSUME_TAC THENL
   [REWRITE_TAC[c_inductive] THEN ASM_SIMP_TAC[C_MEM_SEP] THEN CONJ_TAC THENL
    [CONJ_TAC THENL [ASM_MESON_TAC[C_EMPTY_MEM_OMEGA]; EXISTS_TAC `0` THEN REWRITE_TAC[c_vnat]];
     X_GEN_TAC `x:A` THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[C_VSUCC_MEM_OMEGA];
      ASM_MESON_TAC[c_vnat]]];
    SUBGOAL_THEN `c_mem (C:A set_core) n
      (c_sep C (c_omega C) (\x. ?k. x = c_vnat C k))` MP_TAC THENL
    [ASM_MESON_TAC[C_MEM_OMEGA]; ASM_SIMP_TAC[C_MEM_SEP] THEN MESON_TAC[]]];
   ASM_MESON_TAC[C_VNAT_MEM_OMEGA]]);;
let () = Printf.printf "[OMEGA CHECK] C_VNAT_MEM_LT\n%!";;
let C_VNAT_MEM_LT = prove
 (`!C l k. SetTheoryCore (C:A set_core) /\ k < l ==> c_mem C (c_vnat C k) (c_vnat C l)`,
  GEN_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[LT];
   REPEAT STRIP_TAC THEN ASM_SIMP_TAC[c_vnat; C_MEM_VSUCC] THEN
   ASM_MESON_TAC[LT]]);;
let () = Printf.printf "[OMEGA CHECK] C_VNAT_INJ\n%!";;
let C_VNAT_INJ = prove
 (`!C k l. SetTheoryCore (C:A set_core) /\ c_vnat C k = c_vnat C l ==> k = l`,
  MESON_TAC[LT_CASES; C_VNAT_MEM_LT; C_NOT_MEM_SELF]);;
let () = Printf.printf "[OMEGA CHECK] C_OMEGA_INDUCTION\n%!";;
let C_OMEGA_INDUCTION = prove
 (`!C p. SetTheoryCore (C:A set_core) /\ p (c_empty C) /\
     (!n. c_mem C n (c_omega C) /\ p n ==> p (c_vsucc C n))
     ==> !n. c_mem C n (c_omega C) ==> p n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k. (p:A->bool) (c_vnat (C:A set_core) k)` ASSUME_TAC THENL
  [INDUCT_TAC THEN ASM_REWRITE_TAC[c_vnat] THEN ASM_MESON_TAC[C_VNAT_MEM_OMEGA];
   ASM_MESON_TAC[C_MEM_OMEGA_IFF]]);;
let () = Printf.printf "[OMEGA CHECK] C_OMEGA_MEM_UNIVERSE\n%!";;
let C_OMEGA_MEM_UNIVERSE = prove
 (`!C u. SetTheoryCore (C:A set_core) /\ c_tg_universe C u /\ c_mem C (c_chain C 1) u
    ==> c_mem C (c_omega C) u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c_omega] THEN ASM_MESON_TAC[C_TG_SEP_MEM]);;
let c_natIter = new_recursive_definition num_RECURSION
 `(c_natIter (C:A set_core) z s 0 = z) /\
  (!k. c_natIter C z s (SUC k) = c_app C (c_app C s (c_vnat C k)) (c_natIter C z s k))`;;
let c_natrec = new_definition
 `c_natrec (C:A set_core) z s n = if (?k. n = c_vnat C k)
   then c_natIter C z s (@k. n = c_vnat C k) else c_empty C`;;
let () = Printf.printf "[OMEGA CHECK] C_NATREC_VNAT\n%!";;
let C_NATREC_VNAT = prove
 (`!C z s k. SetTheoryCore (C:A set_core)
    ==> c_natrec C z s (c_vnat C k) = c_natIter C z s k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c_natrec] THEN
  SUBGOAL_THEN `?j. c_vnat (C:A set_core) k = c_vnat C j` ASSUME_TAC THENL
  [EXISTS_TAC `k:num` THEN REFL_TAC; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(@j. c_vnat (C:A set_core) k = c_vnat C j) = k` SUBST1_TAC THENL
  [ASM_MESON_TAC[SELECT_AX; C_VNAT_INJ]; REFL_TAC]);;
let () = Printf.printf "[OMEGA CHECK] C_NATREC_EMPTY\n%!";;
let C_NATREC_EMPTY = prove
 (`!C z s. SetTheoryCore (C:A set_core) ==> c_natrec C z s (c_empty C) = z`,
  MESON_TAC[C_NATREC_VNAT; c_vnat; c_natIter]);;
let () = Printf.printf "[OMEGA CHECK] C_NATREC_VSUCC\n%!";;
let C_NATREC_VSUCC = prove
 (`!C z s n. SetTheoryCore (C:A set_core) /\ c_mem C n (c_omega C)
    ==> c_natrec C z s (c_vsucc C n) = c_app C (c_app C s n) (c_natrec C z s n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?k. n = c_vnat (C:A set_core) k` STRIP_ASSUME_TAC THENL
  [ASM_MESON_TAC[C_MEM_OMEGA_IFF];
   ASM_REWRITE_TAC[GSYM (CONJUNCT2 c_vnat)] THEN
   ASM_SIMP_TAC[C_NATREC_VNAT; c_natIter]]);;
let () = Printf.printf "[OMEGA CHECK] C_NATREC_TYPED\n%!";;
let C_NATREC_TYPED = prove
 (`!C motive z s. SetTheoryCore (C:A set_core) /\ c_mem C z (c_app C motive (c_empty C)) /\
    (!n ih. c_mem C n (c_omega C) /\ c_mem C ih (c_app C motive n)
      ==> c_mem C (c_app C (c_app C s n) ih) (c_app C motive (c_vsucc C n)))
    ==> !n. c_mem C n (c_omega C) ==> c_mem C (c_natrec C z s n) (c_app C motive n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC C_OMEGA_INDUCTION THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[C_NATREC_EMPTY; C_NATREC_VSUCC]);;
let () = Printf.printf "[OMEGA CHECK] C_NATREC_UNIQUE\n%!";;
let C_NATREC_UNIQUE = prove
 (`!C z s f. SetTheoryCore (C:A set_core) /\ f (c_empty C) = z /\
    (!n. c_mem C n (c_omega C) ==> f (c_vsucc C n) = c_app C (c_app C s n) (f n))
    ==> !n. c_mem C n (c_omega C) ==> f n = c_natrec C z s n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC C_OMEGA_INDUCTION THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[C_NATREC_EMPTY; C_NATREC_VSUCC]);;
