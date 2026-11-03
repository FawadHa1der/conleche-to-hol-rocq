(* Faithful foundations for the replacement port.
   Source: con-leche e3fd221f1e43826653e210ff725fb2cc3e0d93f0,
   ConLeche/SetTheory/Core.lean and Derive/{Empty,Sep,Pair,Pt}.lean.
   All derived laws below are proved from SetTheoryCore. No derived law
   is a field of the core assumption. The carrier is polymorphic. *)

let set_core_INDUCT,set_core_RECURSION = define_type
 "set_core = SetCore (A->A->bool) (A->A->A) (A->A) (A->A)
                     ((A->A)->A->A) (num->A)";;

let c_mem = new_recursive_definition set_core_RECURSION
 `c_mem (SetCore m p u w i t) = m`;;
let c_pair = new_recursive_definition set_core_RECURSION
 `c_pair (SetCore m p u w i t) = p`;;
let c_union = new_recursive_definition set_core_RECURSION
 `c_union (SetCore m p u w i t) = u`;;
let c_power = new_recursive_definition set_core_RECURSION
 `c_power (SetCore m p u w i t) = w`;;
let c_image = new_recursive_definition set_core_RECURSION
 `c_image (SetCore m p u w i t) = i`;;
let c_chain = new_recursive_definition set_core_RECURSION
 `c_chain (SetCore m p u w i t) = t`;;

let C_EQUINUMEROUS = new_definition
 `c_equinumerous (C:A set_core) y u <=>
    ?f. (!z. c_mem (C:A set_core) z y ==> c_mem (C:A set_core) (f z) u) /\
        (!z z'. c_mem (C:A set_core) z y /\ c_mem (C:A set_core) z' y /\ f z = f z' ==> z = z') /\
        (!w. c_mem (C:A set_core) w u ==> ?z. c_mem (C:A set_core) z y /\ f z = w)`;;

let C_TG_UNIVERSE = new_definition
 `c_tg_universe (C:A set_core) u <=>
    (!y z. c_mem (C:A set_core) y u /\ c_mem (C:A set_core) z y ==> c_mem (C:A set_core) z u) /\
    (!y z. c_mem (C:A set_core) y u /\ (!w. c_mem (C:A set_core) w z ==> c_mem (C:A set_core) w y) ==> c_mem (C:A set_core) z u) /\
    (!y. c_mem (C:A set_core) y u ==> ?p. c_mem (C:A set_core) p u /\
          !z. (!w. c_mem (C:A set_core) w z ==> c_mem (C:A set_core) w y) ==> c_mem (C:A set_core) z p) /\
    (!y. (!w. c_mem (C:A set_core) w y ==> c_mem (C:A set_core) w u)
         ==> c_equinumerous (C:A set_core) y u \/ c_mem (C:A set_core) y u)`;;

let SET_THEORY_CORE = new_definition
 `SetTheoryCore (C:A set_core) <=>
    (!x y. (!z. c_mem (C:A set_core) z x <=> c_mem (C:A set_core) z y) ==> x = y) /\
    (!z a b. c_mem (C:A set_core) z (c_pair (C:A set_core) a b) <=> z = a \/ z = b) /\
    (!z x. c_mem (C:A set_core) z (c_union (C:A set_core) x) <=> ?y. c_mem (C:A set_core) y x /\ c_mem (C:A set_core) z y) /\
    (!z x. c_mem (C:A set_core) z (c_power (C:A set_core) x) <=> !w. c_mem (C:A set_core) w z ==> c_mem (C:A set_core) w x) /\
    (!x. (?y. c_mem (C:A set_core) y x) ==> ?y. c_mem (C:A set_core) y x /\
          ~(?z. c_mem (C:A set_core) z y /\ c_mem (C:A set_core) z x)) /\
    (!f a z. c_mem (C:A set_core) z (c_image (C:A set_core) f a) <=> ?w. c_mem (C:A set_core) w a /\ z = f w) /\
    (!n. c_mem (C:A set_core) (c_chain (C:A set_core) n) (c_chain (C:A set_core) (SUC n))) /\
    (!n. c_tg_universe (C:A set_core) (c_chain (C:A set_core) n))`;;

(* The hypotheses here have exactly the six ZF operations/laws and the
   universe chain of the pinned upstream core. Choice belongs to HOL. *)
let () = Printf.printf "[CORE CHECK] C_EXT\n%!";;
let C_EXT = prove
 (`!C x y. SetTheoryCore (C:A set_core) /\ (!z. c_mem (C:A set_core) z x <=> c_mem (C:A set_core) z y) ==> x = y`,
  REWRITE_TAC[SET_THEORY_CORE] THEN MESON_TAC[]);;
let () = Printf.printf "[CORE CHECK] C_MEM_PAIR\n%!";;
let C_MEM_PAIR = prove
 (`!C z a b. SetTheoryCore (C:A set_core) ==> (c_mem (C:A set_core) z (c_pair (C:A set_core) a b) <=> z = a \/ z = b)`,
  REWRITE_TAC[SET_THEORY_CORE] THEN MESON_TAC[]);;
let () = Printf.printf "[CORE CHECK] C_MEM_UNION\n%!";;
let C_MEM_UNION = prove
 (`!C z x. SetTheoryCore (C:A set_core) ==> (c_mem (C:A set_core) z (c_union (C:A set_core) x) <=> ?y. c_mem (C:A set_core) y x /\ c_mem (C:A set_core) z y)`,
  REWRITE_TAC[SET_THEORY_CORE] THEN MESON_TAC[]);;
let () = Printf.printf "[CORE CHECK] C_MEM_POWER\n%!";;
let C_MEM_POWER = prove
 (`!C z x. SetTheoryCore (C:A set_core) ==> (c_mem (C:A set_core) z (c_power (C:A set_core) x) <=> !w. c_mem (C:A set_core) w z ==> c_mem (C:A set_core) w x)`,
  REWRITE_TAC[SET_THEORY_CORE] THEN MESON_TAC[]);;
let () = Printf.printf "[CORE CHECK] C_REGULARITY\n%!";;
let C_REGULARITY = prove
 (`!C x. SetTheoryCore (C:A set_core) /\ (?y. c_mem (C:A set_core) y x)
    ==> ?y. c_mem (C:A set_core) y x /\ ~(?z. c_mem (C:A set_core) z y /\ c_mem (C:A set_core) z x)`,
  REWRITE_TAC[SET_THEORY_CORE] THEN MESON_TAC[]);;
let () = Printf.printf "[CORE CHECK] C_MEM_IMAGE\n%!";;
let C_MEM_IMAGE = prove
 (`!C f a z. SetTheoryCore (C:A set_core) ==> (c_mem (C:A set_core) z (c_image (C:A set_core) f a) <=> ?w. c_mem (C:A set_core) w a /\ z = f w)`,
  REWRITE_TAC[SET_THEORY_CORE] THEN MESON_TAC[]);;
let () = Printf.printf "[CORE CHECK] C_CHAIN_MEM\n%!";;
let C_CHAIN_MEM = prove
 (`!C n. SetTheoryCore (C:A set_core) ==> c_mem (C:A set_core) (c_chain (C:A set_core) n) (c_chain (C:A set_core) (SUC n))`,
  REWRITE_TAC[SET_THEORY_CORE] THEN MESON_TAC[]);;
let () = Printf.printf "[CORE CHECK] C_CHAIN_TG\n%!";;
let C_CHAIN_TG = prove
 (`!C n. SetTheoryCore (C:A set_core) ==> c_tg_universe (C:A set_core) (c_chain (C:A set_core) n)`,
  REWRITE_TAC[SET_THEORY_CORE] THEN MESON_TAC[]);;
let () = Printf.printf "[CORE CHECK] C_TG_TRANS\n%!";;
let C_TG_TRANS = prove
 (`!C u y z. c_tg_universe (C:A set_core) u /\ c_mem (C:A set_core) y u /\ c_mem (C:A set_core) z y ==> c_mem (C:A set_core) z u`,
  REWRITE_TAC[C_TG_UNIVERSE] THEN MESON_TAC[]);;

let () = Printf.printf "[CORE CHECK] C_EMPTY_EXISTS\n%!";;
let C_EMPTY_EXISTS = prove
 (`!C. SetTheoryCore (C:A set_core) ==> ?e. !z. ~(c_mem (C:A set_core) z e)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (ISPECL [`C:A set_core`; `c_chain (C:A set_core) (SUC 0)`] C_REGULARITY) THEN
  ANTS_TAC THENL
  [ASM_REWRITE_TAC[] THEN EXISTS_TAC `c_chain (C:A set_core) 0` THEN ASM_SIMP_TAC[C_CHAIN_MEM];
   DISCH_THEN (X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `e:A` THEN ASM_MESON_TAC[C_CHAIN_TG; C_TG_TRANS]]);;

let c_empty = new_definition
 `c_empty (C:A set_core) = (@e. !z. ~(c_mem (C:A set_core) z e))`;;
let () = Printf.printf "[CORE CHECK] C_NOT_MEM_EMPTY\n%!";;
let C_NOT_MEM_EMPTY = prove
 (`!C z. SetTheoryCore (C:A set_core) ==> ~(c_mem (C:A set_core) z (c_empty (C:A set_core)))`,
  GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (SELECT_RULE
    (MATCH_MP C_EMPTY_EXISTS (ASSUME `SetTheoryCore (C:A set_core)`))) THEN
  REWRITE_TAC[GSYM c_empty] THEN MESON_TAC[]);;

let () = Printf.printf "[CORE CHECK] C_NOT_MEM_SELF\n%!";;
let C_NOT_MEM_SELF = prove
 (`!C x. SetTheoryCore (C:A set_core) ==> ~(c_mem (C:A set_core) x x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (ISPECL [`C:A set_core`; `c_pair (C:A set_core) x x`] C_REGULARITY) THEN
  ASM_SIMP_TAC[C_MEM_PAIR] THEN MESON_TAC[]);;

let () = Printf.printf "[CORE CHECK] C_NO_TWO_CYCLE\n%!";;
let C_NO_TWO_CYCLE = prove
 (`!C a b. SetTheoryCore (C:A set_core) /\ c_mem (C:A set_core) a b ==> ~(c_mem (C:A set_core) b a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (ISPECL [`C:A set_core`; `c_pair (C:A set_core) a b`] C_REGULARITY) THEN
  ASM_SIMP_TAC[C_MEM_PAIR] THEN ASM_MESON_TAC[]);;

let c_sep = new_definition
 `c_sep (C:A set_core) a p =
    if (?x. c_mem (C:A set_core) x a /\ p x)
    then c_image (C:A set_core) (\x. if p x then x else (@w. c_mem (C:A set_core) w a /\ p w)) a
    else c_empty (C:A set_core)`;;

let () = Printf.printf "[CORE CHECK] C_MEM_SEP\n%!";;
let C_MEM_SEP = prove
 (`!C a p z. SetTheoryCore (C:A set_core)
    ==> (c_mem (C:A set_core) z (c_sep (C:A set_core) a p) <=> c_mem (C:A set_core) z a /\ p z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_sep] THEN
  COND_CASES_TAC THENL
  [SUBGOAL_THEN
    `c_mem (C:A set_core) (@w. c_mem (C:A set_core) w a /\ p w) a /\ p (@w. c_mem (C:A set_core) w a /\ p w)`
    STRIP_ASSUME_TAC THENL
   [ACCEPT_TAC (SELECT_RULE (ASSUME `?x:A. c_mem (C:A set_core) x a /\ p x`));
    ASM_SIMP_TAC[C_MEM_IMAGE] THEN EQ_TAC THENL
    [DISCH_THEN (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
     FIRST_X_ASSUM SUBST1_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
     STRIP_TAC THEN EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[]]];
   ASM_SIMP_TAC[C_NOT_MEM_EMPTY] THEN ASM_MESON_TAC[]]);;

let () = Printf.printf "[CORE CHECK] C_IMAGE_CONGR\n%!";;
let C_IMAGE_CONGR = prove
 (`!C a f g. SetTheoryCore (C:A set_core) /\ (!x. c_mem (C:A set_core) x a ==> f x = g x)
    ==> c_image (C:A set_core) f a = c_image (C:A set_core) g a`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC C_EXT THEN EXISTS_TAC `C:A set_core` THEN
  ASM_SIMP_TAC[C_MEM_IMAGE] THEN ASM_MESON_TAC[]);;

let c_sing = new_definition `c_sing (C:A set_core) a = c_pair (C:A set_core) a a`;;
let () = Printf.printf "[CORE CHECK] C_MEM_SING\n%!";;
let C_MEM_SING = prove
 (`!C z a. SetTheoryCore (C:A set_core) ==> (c_mem (C:A set_core) z (c_sing (C:A set_core) a) <=> z = a)`,
  SIMP_TAC[c_sing; C_MEM_PAIR]);;
let () = Printf.printf "[CORE CHECK] C_SING_INJ\n%!";;
let C_SING_INJ = prove
 (`!C a b. SetTheoryCore (C:A set_core) ==> (c_sing (C:A set_core) a = c_sing (C:A set_core) b <=> a = b)`,
  MESON_TAC[C_MEM_SING]);;
let () = Printf.printf "[CORE CHECK] C_UNION_SING\n%!";;
let C_UNION_SING = prove
 (`!C a. SetTheoryCore (C:A set_core) ==> c_union (C:A set_core) (c_sing (C:A set_core) a) = a`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC C_EXT THEN EXISTS_TAC `C:A set_core` THEN
  ASM_SIMP_TAC[C_MEM_UNION; C_MEM_SING] THEN MESON_TAC[]);;
let () = Printf.printf "[CORE CHECK] C_PAIR_EQ_SING\n%!";;
let C_PAIR_EQ_SING = prove
 (`!C a b d. SetTheoryCore (C:A set_core) /\ c_pair (C:A set_core) a b = c_sing (C:A set_core) d ==> a = d /\ b = d`,
  MESON_TAC[C_MEM_PAIR; C_MEM_SING]);;

let c_kpair = new_definition
 `c_kpair (C:A set_core) a b = c_pair (C:A set_core) (c_sing (C:A set_core) a) (c_pair (C:A set_core) a b)`;;

let () = Printf.printf "[CORE CHECK] C_KPAIR_INJ_LEFT\n%!";;
let C_KPAIR_INJ_LEFT = prove
 (`!C a b d e. SetTheoryCore (C:A set_core) /\ c_kpair (C:A set_core) a b = c_kpair (C:A set_core) d e ==> a = d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `c_mem (C:A set_core) (c_sing (C:A set_core) a) (c_kpair (C:A set_core) d e)` MP_TAC THENL
  [ASM_MESON_TAC[c_kpair; C_MEM_PAIR];
   ASM_SIMP_TAC[c_kpair; C_MEM_PAIR] THEN
   ASM_MESON_TAC[C_SING_INJ; C_PAIR_EQ_SING]]);;

let C_PAIR_INJ_FIXED = prove
 (`!C a b d. SetTheoryCore (C:A set_core) /\
     c_pair C a b = c_pair C a d ==> b = d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
    `c_mem (C:A set_core) b (c_pair C a d) /\
     c_mem C d (c_pair C a b)` MP_TAC THENL
  [ASM_MESON_TAC[C_MEM_PAIR];
   ASM_SIMP_TAC[C_MEM_PAIR] THEN MESON_TAC[]]);;

let () = Printf.printf "[CORE CHECK] C_KPAIR_INJ\n%!";;
let C_KPAIR_INJ = prove
 (`!C a b d e. SetTheoryCore (C:A set_core)
    ==> (c_kpair C a b = c_kpair C d e <=> a = d /\ b = e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
  [DISCH_TAC THEN SUBGOAL_THEN `a:A = d` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[C_KPAIR_INJ_LEFT];
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC (ISPECL [`C:A set_core`; `d:A`; `b:A`; `e:A`] C_PAIR_INJ_FIXED) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC (ISPECL [`C:A set_core`; `c_sing (C:A set_core) d`;
      `c_pair (C:A set_core) d b`; `c_pair (C:A set_core) d e`] C_PAIR_INJ_FIXED) THEN
    ASM_REWRITE_TAC[GSYM c_kpair]];
   STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let () = Printf.printf "[CORE CHECK] C_KPAIR_MEM_NONEMPTY\n%!";;
let C_KPAIR_MEM_NONEMPTY = prove
 (`!C a b z. SetTheoryCore (C:A set_core) /\ c_mem (C:A set_core) z (c_kpair (C:A set_core) a b)
    ==> ?w. c_mem (C:A set_core) w z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c_kpair] THEN
  MESON_TAC[C_MEM_PAIR; C_MEM_SING]);;

let c_ptTag = new_definition
 `c_ptTag (C:A set_core) = c_pair (C:A set_core) (c_empty (C:A set_core)) (c_sing (C:A set_core) (c_sing (C:A set_core) (c_empty (C:A set_core))))`;;
let c_pt = new_definition `c_pt (C:A set_core) = c_sing (C:A set_core) (c_ptTag (C:A set_core))`;;
let c_unit = new_definition `c_unit (C:A set_core) = c_sing (C:A set_core) (c_pt (C:A set_core))`;;
let c_prop = new_definition `c_prop (C:A set_core) = c_power (C:A set_core) (c_unit (C:A set_core))`;;

let () = Printf.printf "[CORE CHECK] C_EMPTY_MEM_PTTAG\n%!";;
let C_EMPTY_MEM_PTTAG = prove
 (`!C. SetTheoryCore (C:A set_core) ==> c_mem (C:A set_core) (c_empty (C:A set_core)) (c_ptTag (C:A set_core))`,
  SIMP_TAC[c_ptTag; C_MEM_PAIR]);;
let () = Printf.printf "[CORE CHECK] C_PTTAG_NE_SING\n%!";;
let C_PTTAG_NE_SING = prove
 (`!C a. SetTheoryCore (C:A set_core) ==> ~(c_ptTag (C:A set_core) = c_sing (C:A set_core) a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [`C:A set_core`; `c_empty (C:A set_core)`;
                  `c_sing (C:A set_core) (c_sing (C:A set_core) (c_empty (C:A set_core)))`; `a:A`] C_PAIR_EQ_SING) THEN
  ASM_REWRITE_TAC[GSYM c_ptTag] THEN ASM_MESON_TAC[C_MEM_SING; C_NOT_MEM_EMPTY]);;
let () = Printf.printf "[CORE CHECK] C_PTTAG_NE_KPAIR\n%!";;
let C_PTTAG_NE_KPAIR = prove
 (`!C a b. SetTheoryCore (C:A set_core) ==> ~(c_ptTag (C:A set_core) = c_kpair (C:A set_core) a b)`,
  MESON_TAC[C_EMPTY_MEM_PTTAG; C_KPAIR_MEM_NONEMPTY; C_NOT_MEM_EMPTY]);;
let () = Printf.printf "[CORE CHECK] C_MEM_PT\n%!";;
let C_MEM_PT = prove
 (`!C z. SetTheoryCore (C:A set_core) ==> (c_mem (C:A set_core) z (c_pt (C:A set_core)) <=> z = c_ptTag (C:A set_core))`,
  SIMP_TAC[c_pt; C_MEM_SING]);;
let () = Printf.printf "[CORE CHECK] C_PT_INHABITED\n%!";;
let C_PT_INHABITED = prove
 (`!C. SetTheoryCore (C:A set_core) ==> c_mem (C:A set_core) (c_ptTag (C:A set_core)) (c_pt (C:A set_core))`,
  SIMP_TAC[C_MEM_PT]);;
let () = Printf.printf "[CORE CHECK] C_PT_NE_EMPTY\n%!";;
let C_PT_NE_EMPTY = prove
 (`!C. SetTheoryCore (C:A set_core) ==> ~(c_pt (C:A set_core) = c_empty (C:A set_core))`,
  MESON_TAC[C_PT_INHABITED; C_NOT_MEM_EMPTY]);;
let () = Printf.printf "[CORE CHECK] C_PT_NE_KPAIR\n%!";;
let C_PT_NE_KPAIR = prove
 (`!C a b. SetTheoryCore (C:A set_core) ==> ~(c_pt (C:A set_core) = c_kpair (C:A set_core) a b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c_pt; c_kpair] THEN
  MESON_TAC[C_PAIR_EQ_SING; C_PTTAG_NE_SING]);;
let () = Printf.printf "[CORE CHECK] C_PT_SUBSINGLETON\n%!";;
let C_PT_SUBSINGLETON = prove
 (`!C x y. SetTheoryCore (C:A set_core) /\ c_mem (C:A set_core) x (c_pt (C:A set_core)) /\ c_mem (C:A set_core) y (c_pt (C:A set_core)) ==> x = y`,
  MESON_TAC[C_MEM_PT]);;
let () = Printf.printf "[CORE CHECK] C_MEM_PROP\n%!";;
let C_MEM_PROP = prove
 (`!C T. SetTheoryCore (C:A set_core)
    ==> (c_mem (C:A set_core) T (c_prop (C:A set_core)) <=> !z. c_mem (C:A set_core) z T ==> z = c_pt (C:A set_core))`,
  SIMP_TAC[c_prop; c_unit; C_MEM_POWER; C_MEM_SING]);;
let () = Printf.printf "[CORE CHECK] C_PT_NOT_MEM_PROP\n%!";;
let C_PT_NOT_MEM_PROP = prove
 (`!C. SetTheoryCore (C:A set_core) ==> ~(c_mem (C:A set_core) (c_pt (C:A set_core)) (c_prop (C:A set_core)))`,
  MESON_TAC[C_MEM_PROP; C_PT_INHABITED; C_NOT_MEM_SELF]);;

(* Regression witnesses distinguishing the upstream construction from the
   old contradictory bundle: pt is inhabited, and Prop is not transitive. *)
let () = Printf.printf "[CORE CHECK] C_PROP_NOT_TRANSITIVE\n%!";;
let C_PROP_NOT_TRANSITIVE = prove
 (`!C. SetTheoryCore (C:A set_core)
    ==> ~(!x y. c_mem (C:A set_core) x y /\ c_mem (C:A set_core) y (c_prop (C:A set_core)) ==> c_mem (C:A set_core) x (c_prop (C:A set_core)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `c_mem (C:A set_core) (c_pt (C:A set_core)) (c_unit (C:A set_core)) /\ c_mem (C:A set_core) (c_unit (C:A set_core)) (c_prop (C:A set_core))`
  STRIP_ASSUME_TAC THENL
  [ASM_SIMP_TAC[c_unit; C_MEM_SING; C_MEM_PROP];
   ASM_MESON_TAC[C_PT_NOT_MEM_PROP]]);;

(* Function graphs and dependent products: Derive/Graphs.lean. *)
let c_graph = new_definition
 `c_graph (C:A set_core) f a = c_image C (\x. c_kpair C x (f x)) a`;;

let C_MEM_GRAPH = prove
 (`!C f a z. SetTheoryCore (C:A set_core)
    ==> (c_mem C z (c_graph C f a) <=> ?x. c_mem C x a /\ z = c_kpair C x (f x))`,
  SIMP_TAC[c_graph; C_MEM_IMAGE]);;

let C_GRAPH_NE_PT = prove
 (`!C f a. SetTheoryCore (C:A set_core) ==> ~(c_graph C f a = c_pt C)`,
  MESON_TAC[C_PT_INHABITED; C_MEM_GRAPH; C_PTTAG_NE_KPAIR]);;

let C_GRAPH_NOT_MEM_PT = prove
 (`!C f a. SetTheoryCore (C:A set_core) ==> ~(c_mem C (c_graph C f a) (c_pt C))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `c_mem (C:A set_core) (c_empty C) (c_graph C f a)` MP_TAC THENL
  [ASM_MESON_TAC[C_MEM_PT; C_EMPTY_MEM_PTTAG];
   ASM_SIMP_TAC[C_MEM_GRAPH] THEN
   DISCH_THEN (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
   SUBGOAL_THEN `c_mem (C:A set_core) (c_sing C x) (c_empty C)` MP_TAC THENL
   [ASM_MESON_TAC[c_kpair; C_MEM_PAIR];
    ASM_SIMP_TAC[C_NOT_MEM_EMPTY]]]);;

let C_GRAPH_CONGR = prove
 (`!C a f g. SetTheoryCore (C:A set_core) /\ (!x. c_mem C x a ==> f x = g x)
    ==> c_graph C f a = c_graph C g a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c_graph] THEN
  MATCH_MP_TAC C_IMAGE_CONGR THEN ASM_SIMP_TAC[]);;

let c_app = new_definition
 `c_app (C:A set_core) f a =
    if f = c_pt C then c_pt C
    else c_union C (c_sep C (c_union C (c_union C f))
                    (\y. c_mem C (c_kpair C a y) f))`;;

let C_APP_PT = prove
 (`!C a. c_app (C:A set_core) (c_pt C) a = c_pt C`,
  REWRITE_TAC[c_app]);;

let C_KPAIR_RIGHT_IN_DOUBLE_UNION = prove
 (`!C f a b. SetTheoryCore (C:A set_core) /\ c_mem C (c_kpair C a b) f
    ==> c_mem C b (c_union C (c_union C f))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[C_MEM_UNION] THEN
  EXISTS_TAC `c_pair (C:A set_core) a b` THEN CONJ_TAC THENL
  [EXISTS_TAC `c_kpair (C:A set_core) a b` THEN ASM_SIMP_TAC[c_kpair; C_MEM_PAIR];
   ASM_SIMP_TAC[C_MEM_PAIR]]);;

let () = Printf.printf "[CORE CHECK] C_APP_UNIQUE\n%!";;
let C_APP_UNIQUE = prove
 (`!C f a b. SetTheoryCore (C:A set_core) /\ ~(f = c_pt C) /\
     c_mem C (c_kpair C a b) f /\
     (!y. c_mem C (c_kpair C a y) f ==> y = b)
    ==> c_app C f a = b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SIMP_TAC[c_app; ASSUME `~(f = c_pt (C:A set_core))`] THEN
  SUBGOAL_THEN
    `c_sep (C:A set_core) (c_union C (c_union C f))
       (\y. c_mem C (c_kpair C a y) f) = c_sing C b`
    SUBST1_TAC THENL
  [MATCH_MP_TAC C_EXT THEN EXISTS_TAC `C:A set_core` THEN
   SIMP_TAC[C_MEM_SEP; C_MEM_SING; ASSUME `SetTheoryCore (C:A set_core)`] THEN
   ASM_MESON_TAC[C_KPAIR_RIGHT_IN_DOUBLE_UNION];
   SIMP_TAC[C_UNION_SING; ASSUME `SetTheoryCore (C:A set_core)`]]);;

let () = Printf.printf "[CORE CHECK] C_APP_GRAPH\n%!";;
let C_APP_GRAPH = prove
 (`!C f a x. SetTheoryCore (C:A set_core) /\ c_mem C x a
    ==> c_app C (c_graph C f a) x = f x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC C_APP_UNIQUE THEN
  ASM_SIMP_TAC[C_GRAPH_NE_PT; C_MEM_GRAPH; C_KPAIR_INJ] THEN
  ASM_MESON_TAC[]);;

let c_sigmaPairs = new_definition
 `c_sigmaPairs (C:A set_core) a b =
    c_union C (c_image C (\x. c_image C (\y. c_kpair C x y) (b x)) a)`;;

let C_MEM_SIGMA_PAIRS = prove
 (`!C a b p. SetTheoryCore (C:A set_core)
    ==> (c_mem C p (c_sigmaPairs C a b) <=>
         ?x y. c_mem C x a /\ c_mem C y (b x) /\ p = c_kpair C x y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c_sigmaPairs] THEN
  ASM_SIMP_TAC[C_MEM_UNION; C_MEM_IMAGE] THEN EQ_TAC THENL
  [DISCH_THEN (X_CHOOSE_THEN `s:A` (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) MP_TAC)) THEN
   ASM_SIMP_TAC[C_MEM_IMAGE] THEN
   DISCH_THEN (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
   MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN ASM_REWRITE_TAC[];
   DISCH_THEN (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
   EXISTS_TAC `c_image (C:A set_core) (\y. c_kpair C x y) (b x)` THEN
   CONJ_TAC THENL
   [EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[C_MEM_IMAGE] THEN EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[]]]);;

let C_SIGMA_PAIRS_CONGR = prove
 (`!C a b d. SetTheoryCore (C:A set_core) /\ (!x. c_mem C x a ==> b x = d x)
    ==> c_sigmaPairs C a b = c_sigmaPairs C a d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC C_EXT THEN EXISTS_TAC `C:A set_core` THEN
  ASM_SIMP_TAC[C_MEM_SIGMA_PAIRS] THEN ASM_MESON_TAC[]);;

let c_piSet = new_definition
 `c_piSet (C:A set_core) a b =
    c_sep C (c_power C (c_sigmaPairs C a b))
      (\f. !x. c_mem C x a ==> ?y. c_mem C (c_kpair C x y) f /\
              !y'. c_mem C (c_kpair C x y') f ==> y' = y)`;;

let C_MEM_PISET = prove
 (`!C a b f. SetTheoryCore (C:A set_core)
    ==> (c_mem C f (c_piSet C a b) <=>
         (!p. c_mem C p f ==> c_mem C p (c_sigmaPairs C a b)) /\
         (!x. c_mem C x a ==> ?y. c_mem C (c_kpair C x y) f /\
                  !y'. c_mem C (c_kpair C x y') f ==> y' = y))`,
  SIMP_TAC[c_piSet; C_MEM_SEP; C_MEM_POWER]);;

let C_PISET_CONGR = prove
 (`!C a b d. SetTheoryCore (C:A set_core) /\ (!x. c_mem C x a ==> b x = d x)
    ==> c_piSet C a b = c_piSet C a d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c_piSet] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC C_SIGMA_PAIRS_CONGR THEN ASM_REWRITE_TAC[]);;

let () = Printf.printf "[CORE CHECK] C_GRAPH_MEM_PISET\n%!";;
let C_GRAPH_MEM_PISET = prove
 (`!C a b f. SetTheoryCore (C:A set_core) /\
     (!x. c_mem C x a ==> c_mem C (f x) (b x))
    ==> c_mem C (c_graph C f a) (c_piSet C a b)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[C_MEM_PISET; C_MEM_GRAPH; C_MEM_SIGMA_PAIRS] THEN
  CONJ_TAC THENL
  [ASM_MESON_TAC[];
   X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXISTS_TAC `(f:A->A) x` THEN
   ASM_SIMP_TAC[C_KPAIR_INJ] THEN ASM_MESON_TAC[]]);;

let C_NE_PT_OF_MEM_PISET = prove
 (`!C a b f. SetTheoryCore (C:A set_core) /\ c_mem C f (c_piSet C a b)
    ==> ~(f = c_pt C)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `c_mem (C:A set_core) (c_ptTag C) (c_sigmaPairs C a b)` MP_TAC THENL
  [ASM_MESON_TAC[C_MEM_PISET; C_PT_INHABITED];
   ASM_SIMP_TAC[C_MEM_SIGMA_PAIRS] THEN ASM_MESON_TAC[C_PTTAG_NE_KPAIR]]);;

let () = Printf.printf "[CORE CHECK] C_APP_MEM_PISET\n%!";;
let C_APP_MEM_PISET = prove
 (`!C a b f x. SetTheoryCore (C:A set_core) /\
     c_mem C f (c_piSet C a b) /\ c_mem C x a
    ==> c_mem C (c_app C f x) (b x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (ISPECL [`C:A set_core`; `a:A`; `b:A->A`; `f:A`] C_MEM_PISET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPEC `x:A`)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `c_app (C:A set_core) f x = y` SUBST1_TAC THENL
  [MATCH_MP_TAC C_APP_UNIQUE THEN ASM_MESON_TAC[C_NE_PT_OF_MEM_PISET];
   SUBGOAL_THEN `c_mem (C:A set_core) (c_kpair C x y) (c_sigmaPairs C a b)` MP_TAC THENL
   [ASM_MESON_TAC[];
    SIMP_TAC[C_MEM_SIGMA_PAIRS; C_KPAIR_INJ;
      ASSUME `SetTheoryCore (C:A set_core)`] THEN MESON_TAC[]]]);;

let () = Printf.printf "[CORE CHECK] C_PISET_PAIR_VALUE\n%!";;
let C_PISET_PAIR_VALUE = prove
 (`!C a b f x y. SetTheoryCore (C:A set_core) /\
     c_mem C f (c_piSet C a b) /\ c_mem C (c_kpair C x y) f
    ==> c_mem C x a /\ c_app C f x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `c_mem (C:A set_core) x a` ASSUME_TAC THENL
  [SUBGOAL_THEN `c_mem (C:A set_core) (c_kpair C x y) (c_sigmaPairs C a b)` MP_TAC THENL
   [ASM_MESON_TAC[C_MEM_PISET];
    SIMP_TAC[C_MEM_SIGMA_PAIRS; C_KPAIR_INJ;
      ASSUME `SetTheoryCore (C:A set_core)`] THEN MESON_TAC[]]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC C_APP_UNIQUE THEN
  ASM_MESON_TAC[C_MEM_PISET; C_NE_PT_OF_MEM_PISET]);;

let () = Printf.printf "[CORE CHECK] C_APP_PAIR_OF_PISET\n%!";;
let C_APP_PAIR_OF_PISET = prove
 (`!C a b f x. SetTheoryCore (C:A set_core) /\
     c_mem C f (c_piSet C a b) /\ c_mem C x a
    ==> c_mem C (c_kpair C x (c_app C f x)) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?y:A. c_mem (C:A set_core) (c_kpair C x y) f` MP_TAC THENL
  [ASM_MESON_TAC[C_MEM_PISET];
   DISCH_THEN (X_CHOOSE_THEN `y:A` ASSUME_TAC) THEN
   ASM_MESON_TAC[C_PISET_PAIR_VALUE]]);;

let () = Printf.printf "[CORE CHECK] C_GRAPH_APP_EQ\n%!";;
let C_GRAPH_APP_EQ = prove
 (`!C a b f. SetTheoryCore (C:A set_core) /\ c_mem C f (c_piSet C a b)
    ==> c_graph C (\x. c_app C f x) a = f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC C_EXT THEN EXISTS_TAC `C:A set_core` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:A` THEN ASM_SIMP_TAC[C_MEM_GRAPH] THEN EQ_TAC THENL
  [ASM_MESON_TAC[C_APP_PAIR_OF_PISET];
   DISCH_TAC THEN
   SUBGOAL_THEN `c_mem (C:A set_core) p (c_sigmaPairs C a b)` MP_TAC THENL
   [ASM_MESON_TAC[C_MEM_PISET];
    ASM_SIMP_TAC[C_MEM_SIGMA_PAIRS] THEN
    DISCH_THEN (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `x:A` THEN ASM_MESON_TAC[C_PISET_PAIR_VALUE]]]);;

let () = Printf.printf "[CORE CHECK] C_PISET_DOM_UNIQUE\n%!";;
let C_PISET_DOM_UNIQUE = prove
 (`!C a b a' b' f. SetTheoryCore (C:A set_core) /\
     c_mem C f (c_piSet C a b) /\ c_mem C f (c_piSet C a' b') ==> a = a'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC C_EXT THEN
  EXISTS_TAC `C:A set_core` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[C_APP_PAIR_OF_PISET; C_PISET_PAIR_VALUE]);;

let C_PISET_EXT = prove
 (`!C a b f g. SetTheoryCore (C:A set_core) /\
     c_mem C f (c_piSet C a b) /\ c_mem C g (c_piSet C a b) /\
     (!x. c_mem C x a ==> c_app C f x = c_app C g x) ==> f = g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
    `c_graph (C:A set_core) (\x. c_app C f x) a = c_graph C (\x. c_app C g x) a`
    MP_TAC THENL
  [MATCH_MP_TAC C_GRAPH_CONGR THEN ASM_REWRITE_TAC[];
   ASM_MESON_TAC[C_GRAPH_APP_EQ]]);;

let () =
  assert (List.length (axioms ()) = 3);
  List.iter (fun (name,th) ->
    assert (hyp th = []);
    Printf.printf "[CORE VERIFIED] %s: %s\n" name (string_of_thm th))
    ["C_EMPTY_EXISTS",C_EMPTY_EXISTS; "C_MEM_SEP",C_MEM_SEP;
     "C_KPAIR_INJ",C_KPAIR_INJ; "C_PT_INHABITED",C_PT_INHABITED;
     "C_PT_NOT_MEM_PROP",C_PT_NOT_MEM_PROP;
     "C_PROP_NOT_TRANSITIVE",C_PROP_NOT_TRANSITIVE;
     "C_APP_GRAPH",C_APP_GRAPH; "C_GRAPH_MEM_PISET",C_GRAPH_MEM_PISET;
     "C_APP_MEM_PISET",C_APP_MEM_PISET;
     "C_GRAPH_APP_EQ",C_GRAPH_APP_EQ;
     "C_PISET_DOM_UNIQUE",C_PISET_DOM_UNIQUE];;
