(* Dependent sums and choice, pinned upstream Derive/{Sigma,Choice}.lean. *)
let c_sigmaSet = new_definition
 `c_sigmaSet (C:A set_core) w a b = if w = 0 then c_truthVal C (?x. c_mem C x a /\ ?y. c_mem C y (b x)) else c_sigmaPairs C a b`;;
let c_spair = new_definition `c_spair (C:A set_core) a b = c_kpair C a b`;;
let () = Printf.printf "[SIGMA CHECK] C_SIGMA_CONGR\n%!";;
let C_SIGMA_CONGR = prove
 (`!C w a b d. SetTheoryCore (C:A set_core) /\ (!x. c_mem C x a ==> b x = d x)
    ==> c_sigmaSet C w a b = c_sigmaSet C w a d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC C_EXT THEN EXISTS_TAC `C:A set_core` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:A` THEN REWRITE_TAC[c_sigmaSet] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[C_MEM_TRUTHVAL; C_MEM_SIGMA_PAIRS] THEN ASM_MESON_TAC[]);;
let () = Printf.printf "[SIGMA CHECK] C_SPAIR_MEM\n%!";;
let C_SPAIR_MEM = prove
 (`!C w a b x y. SetTheoryCore (C:A set_core) /\ ~(w = 0) /\ c_mem C x a /\ c_mem C y (b x)
    ==> c_mem C (c_spair C x y) (c_sigmaSet C w a b)`,
  SIMP_TAC[c_sigmaSet; c_spair; C_MEM_SIGMA_PAIRS] THEN MESON_TAC[]);;
let () = Printf.printf "[SIGMA CHECK] C_PT_MEM_SIGMA\n%!";;
let C_PT_MEM_SIGMA = prove
 (`!C a b x y. SetTheoryCore (C:A set_core) /\ c_mem C x a /\ c_mem C y (b x)
    ==> c_mem C (c_pt C) (c_sigmaSet C 0 a b)`,
  SIMP_TAC[c_sigmaSet; C_MEM_TRUTHVAL] THEN MESON_TAC[]);;
let () = Printf.printf "[SIGMA CHECK] C_MEM_SIGMA_ELIM\n%!";;
let C_MEM_SIGMA_ELIM = prove
 (`!C w a b t. SetTheoryCore (C:A set_core) /\ c_mem C t (c_sigmaSet C w a b)
    ==> ?x y. c_mem C x a /\ c_mem C y (b x) /\ (w = 0 ==> t = c_pt C) /\ (~(w = 0) ==> t = c_spair C x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `c_mem (C:A set_core) t (c_sigmaSet C w a b)` THEN
  REWRITE_TAC[c_sigmaSet; c_spair] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[C_MEM_TRUTHVAL; C_MEM_SIGMA_PAIRS] THEN ASM_MESON_TAC[]);;
let () = Printf.printf "[SIGMA CHECK] C_STRICT_OF_KPAIRS\n%!";;
let C_STRICT_OF_KPAIRS = prove
 (`!C a. SetTheoryCore (C:A set_core) /\ (!z. c_mem C z a ==> ?x y. z = c_kpair C x y)
    ==> c_strict C a`,
  REWRITE_TAC[C_STRICT] THEN MESON_TAC[C_PT_INHABITED; C_PTTAG_NE_KPAIR; C_PT_NE_KPAIR]);;
let () = Printf.printf "[SIGMA CHECK] C_STRICT_SIGMA_PAIRS\n%!";;
let C_STRICT_SIGMA_PAIRS = prove
 (`!C a b. SetTheoryCore (C:A set_core) ==> c_strict C (c_sigmaPairs C a b)`,
  MESON_TAC[C_STRICT_OF_KPAIRS; C_MEM_SIGMA_PAIRS]);;
let () = Printf.printf "[SIGMA CHECK] C_SIGMA_MEM_TYU_TG\n%!";;
let C_LEVEL_MAX_BOUNDS = prove
 (`!u v:num. u <= MAX u v /\ v <= MAX u v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN ASM_MESON_TAC[LE_CASES; LE_REFL]);;
let C_SIGMA_MEM_TYU_TG = prove
 (`!C u v a b. SetTheoryCore (C:A set_core) /\ c_mem C a (c_tg C u) /\
    (!x. c_mem C x a ==> c_mem C (b x) (c_tg C v))
    ==> c_mem C (c_sigmaSet C (MAX u v) a b) (c_tyU C (MAX u v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `MAX u v = 0` THENL
  [ASM_SIMP_TAC[c_sigmaSet; C_TYU_ZERO; C_TRUTHVAL_IN_PROP];
   ASM_SIMP_TAC[c_sigmaSet; C_MEM_TYU; C_IS_TY; C_STRICT_SIGMA_PAIRS] THEN
   MATCH_MP_TAC C_TG_SIGMA_PAIRS_MEM THEN ASM_SIMP_TAC[C_TG_POS] THEN
   ASM_MESON_TAC[C_TG_MONO; C_LEVEL_MAX_BOUNDS]]);;
let () = Printf.printf "[SIGMA CHECK] C_SIGMA_MEM_TYU\n%!";;
let C_SIGMA_MEM_TYU = prove
 (`!C u v a b. SetTheoryCore (C:A set_core) /\ c_mem C a (c_tyU C u) /\
    (!x. c_mem C x a ==> c_mem C (b x) (c_tyU C v))
    ==> c_mem C (c_sigmaSet C (MAX u v) a b) (c_tyU C (MAX u v))`,
  MESON_TAC[C_SIGMA_MEM_TYU_TG; C_MEM_TYU]);;
let () = Printf.printf "[SIGMA CHECK] C_SIGMA_REGIME\n%!";;
let C_SIGMA_REGIME = prove
 (`!C w a b. SetTheoryCore (C:A set_core) ==> (w = 0 ==> c_mem C (c_sigmaSet C w a b) (c_prop C)) /\
    (~(w = 0) ==> c_strict C (c_sigmaSet C w a b))`,
  SIMP_TAC[c_sigmaSet; C_TRUTHVAL_IN_PROP; C_STRICT_SIGMA_PAIRS]);;
let c_sfst = new_definition
 `c_sfst (C:A set_core) p = if (?a b. p = c_kpair C a b) then @a. ?b. p = c_kpair C a b else c_pt C`;;
let c_ssnd = new_definition
 `c_ssnd (C:A set_core) p = if (?a b. p = c_kpair C a b) then @b. p = c_kpair C (c_sfst C p) b else c_pt C`;;
let () = Printf.printf "[SIGMA CHECK] C_SFST_KPAIR\n%!";;
let C_SFST_KPAIR = prove
 (`!C x y. SetTheoryCore (C:A set_core) ==> c_sfst C (c_kpair C x y) = x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_sfst] THEN
  SUBGOAL_THEN `?a b. c_kpair (C:A set_core) x y = c_kpair C a b` ASSUME_TAC THENL
  [MESON_TAC[]; ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SELECT_UNIQUE THEN ASM_MESON_TAC[C_KPAIR_INJ]]);;
let () = Printf.printf "[SIGMA CHECK] C_SSND_KPAIR\n%!";;
let C_SSND_KPAIR = prove
 (`!C x y. SetTheoryCore (C:A set_core) ==> c_ssnd C (c_kpair C x y) = y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_ssnd] THEN
  SUBGOAL_THEN `?a b. c_kpair (C:A set_core) x y = c_kpair C a b` ASSUME_TAC THENL
  [MESON_TAC[]; ASM_SIMP_TAC[C_SFST_KPAIR] THEN MATCH_MP_TAC SELECT_UNIQUE THEN ASM_MESON_TAC[C_KPAIR_INJ]]);;
let () = Printf.printf "[SIGMA CHECK] C_SFST_PT\n%!";;
let C_SFST_PT = prove
 (`!C. SetTheoryCore (C:A set_core) ==> c_sfst C (c_pt C) = c_pt C`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_sfst] THEN COND_CASES_TAC THEN ASM_MESON_TAC[C_PT_NE_KPAIR]);;
let () = Printf.printf "[SIGMA CHECK] C_SSND_PT\n%!";;
let C_SSND_PT = prove
 (`!C. SetTheoryCore (C:A set_core) ==> c_ssnd C (c_pt C) = c_pt C`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_ssnd] THEN COND_CASES_TAC THEN ASM_MESON_TAC[C_PT_NE_KPAIR]);;
let () = Printf.printf "[SIGMA CHECK] C_KPAIR_NE_EMPTY\n%!";;
let C_KPAIR_NE_EMPTY = prove
 (`!C x y. SetTheoryCore (C:A set_core) ==> ~(c_kpair C x y = c_empty C)`,
  REWRITE_TAC[c_kpair] THEN MESON_TAC[C_MEM_PAIR; C_NOT_MEM_EMPTY]);;
let () = Printf.printf "[SIGMA CHECK] C_SFST_EMPTY\n%!";;
let C_SFST_EMPTY = prove
 (`!C. SetTheoryCore (C:A set_core) ==> c_sfst C (c_empty C) = c_pt C`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_sfst] THEN COND_CASES_TAC THEN ASM_MESON_TAC[C_KPAIR_NE_EMPTY]);;
let () = Printf.printf "[SIGMA CHECK] C_SSND_EMPTY\n%!";;
let C_SSND_EMPTY = prove
 (`!C. SetTheoryCore (C:A set_core) ==> c_ssnd C (c_empty C) = c_pt C`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_ssnd] THEN COND_CASES_TAC THEN ASM_MESON_TAC[C_KPAIR_NE_EMPTY]);;
let c_unitSetAt = new_definition
 `c_unitSetAt (C:A set_core) w = if w = 0 then c_unit C else c_sing C (c_empty C)`;;
let c_unitAt = new_definition `c_unitAt (C:A set_core) w = if w = 0 then c_pt C else c_empty C`;;
let () = Printf.printf "[SIGMA CHECK] C_MEM_UNITSETAT\n%!";;
let C_MEM_UNITSETAT = prove
 (`!C w z. SetTheoryCore (C:A set_core) ==> (c_mem C z (c_unitSetAt C w) <=> z = c_unitAt C w)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_unitSetAt; c_unitAt] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[c_unit; C_MEM_SING]);;
let () = Printf.printf "[SIGMA CHECK] C_UNITAT_MEM_UNITSETAT\n%!";;
let C_UNITAT_MEM_UNITSETAT = prove
 (`!C w. SetTheoryCore (C:A set_core) ==> c_mem C (c_unitAt C w) (c_unitSetAt C w)`, SIMP_TAC[C_MEM_UNITSETAT]);;
let () = Printf.printf "[SIGMA CHECK] C_STRICT_SING_EMPTY\n%!";;
let C_STRICT_SING_EMPTY = prove
 (`!C. SetTheoryCore (C:A set_core) ==> c_strict C (c_sing C (c_empty C))`,
  REWRITE_TAC[C_STRICT] THEN MESON_TAC[C_MEM_SING; C_MEM_PT; C_EMPTY_MEM_PTTAG; C_NOT_MEM_EMPTY; C_PT_NE_EMPTY]);;
let () = Printf.printf "[SIGMA CHECK] C_UNITSETAT_MEM_TYU\n%!";;
let C_UNITSETAT_MEM_TYU = prove
 (`!C w. SetTheoryCore (C:A set_core) ==> c_mem C (c_unitSetAt C w) (c_tyU C w)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `w = 0` THENL
  [ASM_SIMP_TAC[c_unitSetAt; C_TYU_ZERO; C_UNIT_MEM_PROP];
   ASM_SIMP_TAC[c_unitSetAt; C_MEM_TYU; C_IS_TY; C_STRICT_SING_EMPTY] THEN
   ASM_MESON_TAC[C_TG_SING_MEM; C_TG_POS; C_EMPTY_MEM_TG]]);;
let () = Printf.printf "[SIGMA CHECK] C_UNITSETAT_REGIME\n%!";;
let C_UNITSETAT_REGIME = prove
 (`!C w. SetTheoryCore (C:A set_core) ==> (w = 0 ==> c_mem C (c_unitSetAt C w) (c_prop C)) /\
    (~(w = 0) ==> c_strict C (c_unitSetAt C w))`,
  SIMP_TAC[c_unitSetAt; C_UNIT_MEM_PROP; C_STRICT_SING_EMPTY]);;
let c_schoice = new_definition
 `c_schoice (C:A set_core) a = if (?x. c_mem C x a) then @x. c_mem C x a else a`;;
let () = Printf.printf "[SIGMA CHECK] C_SCHOICE_MEM\n%!";;
let C_SCHOICE_MEM = prove
 (`!C a x. c_mem (C:A set_core) x a ==> c_mem C (c_schoice C a) a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_schoice] THEN COND_CASES_TAC THENL
  [CONV_TAC SELECT_CONV THEN ASM_REWRITE_TAC[]; ASM_MESON_TAC[]]);;
let () = Printf.printf "[SIGMA CHECK] C_SCHOICE_EMPTY\n%!";;
let C_SCHOICE_EMPTY = prove
 (`!C. SetTheoryCore (C:A set_core) ==> c_schoice C (c_empty C) = c_empty C`,
  SIMP_TAC[c_schoice; C_NOT_MEM_EMPTY]);;

let sigma_theorems = [
  "C_SIGMA_CONGR", C_SIGMA_CONGR;
  "C_SPAIR_MEM", C_SPAIR_MEM;
  "C_PT_MEM_SIGMA", C_PT_MEM_SIGMA;
  "C_MEM_SIGMA_ELIM", C_MEM_SIGMA_ELIM;
  "C_STRICT_OF_KPAIRS", C_STRICT_OF_KPAIRS;
  "C_STRICT_SIGMA_PAIRS", C_STRICT_SIGMA_PAIRS;
  "C_LEVEL_MAX_BOUNDS", C_LEVEL_MAX_BOUNDS;
  "C_SIGMA_MEM_TYU_TG", C_SIGMA_MEM_TYU_TG;
  "C_SIGMA_MEM_TYU", C_SIGMA_MEM_TYU;
  "C_SIGMA_REGIME", C_SIGMA_REGIME;
  "C_SFST_KPAIR", C_SFST_KPAIR;
  "C_SSND_KPAIR", C_SSND_KPAIR;
  "C_SFST_PT", C_SFST_PT;
  "C_SSND_PT", C_SSND_PT;
  "C_KPAIR_NE_EMPTY", C_KPAIR_NE_EMPTY;
  "C_SFST_EMPTY", C_SFST_EMPTY;
  "C_SSND_EMPTY", C_SSND_EMPTY;
  "C_MEM_UNITSETAT", C_MEM_UNITSETAT;
  "C_UNITAT_MEM_UNITSETAT", C_UNITAT_MEM_UNITSETAT;
  "C_STRICT_SING_EMPTY", C_STRICT_SING_EMPTY;
  "C_UNITSETAT_MEM_TYU", C_UNITSETAT_MEM_TYU;
  "C_UNITSETAT_REGIME", C_UNITSETAT_REGIME;
  "C_SCHOICE_MEM", C_SCHOICE_MEM;
  "C_SCHOICE_EMPTY", C_SCHOICE_EMPTY;
];;
let () =
  assert (List.length (axioms ()) = 3);
  List.iter (fun (name,th) -> if not (hyp th = []) then failwith ("Open theorem: " ^ name)) sigma_theorems;
  Printf.printf "SIGMA AUDIT: %d closed theorems; standard HOL axioms only\n%!" (List.length sigma_theorems);;
