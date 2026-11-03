(* Tagged constructor sums and countable unions. SetModel/{TaggedSum,Iter}.lean. *)
let c_natFibre = new_definition
 `c_natFibre (C:A set_core) (f:num->A) k = if (?i. k = c_vnat C i) then f (@i. k = c_vnat C i) else c_empty C`;;
let () = Printf.printf "[TAGGED CHECK] C_NATFIBRE_VNAT\n%!";;
let C_NATFIBRE_VNAT = prove
 (`!C f i. SetTheoryCore (C:A set_core) ==> c_natFibre C f (c_vnat C i) = f i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_natFibre] THEN
  SUBGOAL_THEN `?j. c_vnat (C:A set_core) i = c_vnat C j` ASSUME_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN ASM_MESON_TAC[C_VNAT_INJ]);;
let () = Printf.printf "[TAGGED CHECK] C_NATFIBRE_OF_MEM\n%!";;
let C_NATFIBRE_OF_MEM = prove
 (`!C f k. SetTheoryCore (C:A set_core) /\ c_mem C k (c_omega C) ==> ?i. k = c_vnat C i /\ c_natFibre C f k = f i`,
  MESON_TAC[C_MEM_OMEGA_IFF; C_NATFIBRE_VNAT]);;
let c_sumSet = new_definition
 `c_sumSet (C:A set_core) w f = c_sigmaSet C w (c_omega C) (c_natFibre C f)`;;
let c_inj = new_definition `c_inj (C:A set_core) i a = c_kpair C (c_vnat C i) a`;;
let () = Printf.printf "[TAGGED CHECK] C_INJ_MEM\n%!";;
let C_INJ_MEM = prove
 (`!C w f i a. SetTheoryCore (C:A set_core) /\ ~(w = 0) /\ c_mem C a (f i) ==> c_mem C (c_inj C i a) (c_sumSet C w f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_sumSet; c_inj; GSYM c_spair] THEN
  MATCH_MP_TAC C_SPAIR_MEM THEN ASM_SIMP_TAC[C_VNAT_MEM_OMEGA; C_NATFIBRE_VNAT]);;
let () = Printf.printf "[TAGGED CHECK] C_PT_MEM_SUMSET_ZERO\n%!";;
let C_PT_MEM_SUMSET_ZERO = prove
 (`!C f i a. SetTheoryCore (C:A set_core) /\ c_mem C a (f i) ==> c_mem C (c_pt C) (c_sumSet C 0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_sumSet] THEN MATCH_MP_TAC C_PT_MEM_SIGMA THEN
  EXISTS_TAC `c_vnat (C:A set_core) i` THEN EXISTS_TAC `a:A` THEN ASM_SIMP_TAC[C_VNAT_MEM_OMEGA; C_NATFIBRE_VNAT]);;
let () = Printf.printf "[TAGGED CHECK] C_SUMSET_ELIM\n%!";;
let C_SUMSET_ELIM = prove
 (`!C w f x. SetTheoryCore (C:A set_core) /\ ~(w = 0) /\ c_mem C x (c_sumSet C w f)
    ==> ?i a. c_mem C a (f i) /\ x = c_inj C i a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `c_mem (C:A set_core) x (c_sumSet C w f)` THEN
  ASM_SIMP_TAC[c_sumSet; c_sigmaSet; C_MEM_SIGMA_PAIRS; c_inj] THEN
  DISCH_THEN (X_CHOOSE_THEN `k:A` (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC (ISPECL [`C:A set_core`; `f:num->A`; `k:A`] C_NATFIBRE_OF_MEM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN EXISTS_TAC `i:num` THEN EXISTS_TAC `a:A` THEN ASM_MESON_TAC[]);;
let () = Printf.printf "[TAGGED CHECK] C_SUMSET_ZERO_ELIM\n%!";;
let C_SUMSET_ZERO_ELIM = prove
 (`!C f x. SetTheoryCore (C:A set_core) /\ c_mem C x (c_sumSet C 0 f) ==> x = c_pt C /\ ?i a. c_mem C a (f i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `c_mem (C:A set_core) x (c_sumSet C 0 f)` THEN
  ASM_SIMP_TAC[c_sumSet; c_sigmaSet; C_MEM_TRUTHVAL] THEN ASM_MESON_TAC[C_NATFIBRE_OF_MEM]);;
let () = Printf.printf "[TAGGED CHECK] C_INJ_INJ\n%!";;
let C_INJ_INJ = prove
 (`!C i j a b. SetTheoryCore (C:A set_core) /\ c_inj C i a = c_inj C j b ==> i = j /\ a = b`,
  REWRITE_TAC[c_inj] THEN MESON_TAC[C_KPAIR_INJ; C_VNAT_INJ]);;
let () = Printf.printf "[TAGGED CHECK] C_SUMSET_MEM_TYU\n%!";;
let C_SUMSET_MEM_TYU = prove
 (`!C w f. SetTheoryCore (C:A set_core) /\ ~(w = 0) /\ (!i. c_mem C (f i) (c_tyU C w))
    ==> c_mem C (c_sumSet C w f) (c_tyU C w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC (ISPECL [`C:A set_core`; `w:num`; `w:num`; `c_omega (C:A set_core)`; `c_natFibre (C:A set_core) f`] C_SIGMA_MEM_TYU) THEN
  REWRITE_TAC[MAX; LE_REFL; GSYM c_sumSet] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[C_OMEGA_MEM_TYU] THEN ASM_MESON_TAC[C_NATFIBRE_OF_MEM]);;
let () = Printf.printf "[TAGGED CHECK] C_SUMSET_ZERO_MEM_PROP\n%!";;
let C_SUMSET_ZERO_MEM_PROP = prove
 (`!C f. SetTheoryCore (C:A set_core) ==> c_mem C (c_sumSet C 0 f) (c_prop C)`,
  SIMP_TAC[c_sumSet; c_sigmaSet; C_TRUTHVAL_IN_PROP]);;
let () = Printf.printf "[TAGGED CHECK] C_STRICT_SUMSET\n%!";;
let C_STRICT_SUMSET = prove
 (`!C w f. SetTheoryCore (C:A set_core) /\ ~(w = 0) ==> c_strict C (c_sumSet C w f)`,
  SIMP_TAC[c_sumSet; c_sigmaSet; C_STRICT_SIGMA_PAIRS]);;
let c_natUnion = new_definition
 `c_natUnion (C:A set_core) f = c_union C (c_image C (c_natFibre C f) (c_omega C))`;;
let () = Printf.printf "[TAGGED CHECK] C_MEM_NATUNION\n%!";;
let C_MEM_NATUNION = prove
 (`!C f x. SetTheoryCore (C:A set_core) ==> (c_mem C x (c_natUnion C f) <=> ?n. c_mem C x (f n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[c_natUnion; C_MEM_FAMUNION] THEN
  EQ_TAC THENL
  [DISCH_THEN (X_CHOOSE_THEN `k:A` STRIP_ASSUME_TAC) THEN ASM_MESON_TAC[C_NATFIBRE_OF_MEM];
   DISCH_THEN (X_CHOOSE_THEN `n:num` ASSUME_TAC) THEN EXISTS_TAC `c_vnat (C:A set_core) n` THEN
   ASM_SIMP_TAC[C_VNAT_MEM_OMEGA; C_NATFIBRE_VNAT]]);;
let () = Printf.printf "[TAGGED CHECK] C_NATUNION_MEM_TG_POS\n%!";;
let C_NATUNION_MEM_TG_POS = prove
 (`!C w f. SetTheoryCore (C:A set_core) /\ ~(w = 0) /\ (!n. c_mem C (f n) (c_tg C w))
    ==> c_mem C (c_natUnion C f) (c_tg C w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_natUnion] THEN MATCH_MP_TAC C_TG_UNION_MEM THEN ASM_SIMP_TAC[C_TG_POS] THEN
  MATCH_MP_TAC C_TG_IMAGE_MEM THEN ASM_SIMP_TAC[C_TG_POS; C_OMEGA_MEM_TG] THEN ASM_MESON_TAC[C_NATFIBRE_OF_MEM]);;

let taggedsum_theorems = [
  "C_NATFIBRE_VNAT", C_NATFIBRE_VNAT;
  "C_NATFIBRE_OF_MEM", C_NATFIBRE_OF_MEM;
  "C_INJ_MEM", C_INJ_MEM;
  "C_PT_MEM_SUMSET_ZERO", C_PT_MEM_SUMSET_ZERO;
  "C_SUMSET_ELIM", C_SUMSET_ELIM;
  "C_SUMSET_ZERO_ELIM", C_SUMSET_ZERO_ELIM;
  "C_INJ_INJ", C_INJ_INJ;
  "C_SUMSET_MEM_TYU", C_SUMSET_MEM_TYU;
  "C_SUMSET_ZERO_MEM_PROP", C_SUMSET_ZERO_MEM_PROP;
  "C_STRICT_SUMSET", C_STRICT_SUMSET;
  "C_MEM_NATUNION", C_MEM_NATUNION;
  "C_NATUNION_MEM_TG_POS", C_NATUNION_MEM_TG_POS;
];;
let () =
  assert (List.length (axioms ()) = 3);
  List.iter (fun (name,th) -> if not (hyp th = []) then failwith ("Open theorem: " ^ name)) taggedsum_theorems;
  Printf.printf "TAGGEDSUM AUDIT: %d closed theorems; standard HOL axioms only\n%!" (List.length taggedsum_theorems);;
