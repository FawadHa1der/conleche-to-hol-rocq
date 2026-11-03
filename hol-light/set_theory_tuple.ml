(* Simultaneous set-valued family fixed points. Derive/LfpTuple.lean.
   Every fibre is represented inside the primitive set model. *)
let c_inTupleSpace = new_definition
 `c_inTupleSpace (C:A set_core) w k is x <=> !m. m < k ==> c_mem C (x m) (c_famSpace C w (is m))`;;
let c_tupleLe = new_definition
 `c_tupleLe (C:A set_core) k is x y <=> !m. m < k ==> c_famLe C (is m) (x m) (y m)`;;
let () = Printf.printf "[TUPLE CHECK] C_TUPLELE_REFL\n%!";;
let C_TUPLELE_REFL = prove
 (`!C k is x. c_tupleLe (C:A set_core) k is x x`, SIMP_TAC[c_tupleLe; C_FAMLE_REFL]);;
let () = Printf.printf "[TUPLE CHECK] C_TUPLELE_TRANS\n%!";;
let C_TUPLELE_TRANS = prove
 (`!C k is x y z. c_tupleLe (C:A set_core) k is x y /\ c_tupleLe C k is y z ==> c_tupleLe C k is x z`,
  REWRITE_TAC[c_tupleLe] THEN MESON_TAC[C_FAMLE_TRANS]);;
let c_isClosedTuple = new_definition
 `c_isClosedTuple (C:A set_core) w k is phi x <=> c_inTupleSpace C w k is x /\ c_tupleLe C k is (phi x) x`;;
let c_monoTuple = new_definition
 `c_monoTuple (C:A set_core) w k is phi <=> !x y. c_inTupleSpace C w k is x /\ c_inTupleSpace C w k is y /\
    c_tupleLe C k is x y ==> c_tupleLe C k is (phi x) (phi y)`;;
let c_mapsTuple = new_definition
 `c_mapsTuple (C:A set_core) w k is phi <=> !x. c_inTupleSpace C w k is x ==> c_inTupleSpace C w k is (phi x)`;;
let c_rawFibre = new_definition
 `c_rawFibre (C:A set_core) w k is phi m i = c_sep C
    (c_app C ((@l. c_isClosedTuple C w k is phi l) m) i)
    (\x. !l. c_isClosedTuple C w k is phi l ==> c_mem C x (c_app C (l m) i))`;;
let () = Printf.printf "[TUPLE CHECK] C_RAWFIBRE_SPEC\n%!";;
let C_RAWFIBRE_SPEC = prove
 (`!C w k is phi m i x. SetTheoryCore (C:A set_core) /\ (?l. c_isClosedTuple C w k is phi l)
    ==> (c_mem C x (c_rawFibre C w k is phi m i) <=> !l. c_isClosedTuple C w k is phi l ==> c_mem C x (c_app C (l m) i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `c_isClosedTuple (C:A set_core) w k is phi (@l. c_isClosedTuple C w k is phi l)` ASSUME_TAC THENL
  [CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[];
   ASM_SIMP_TAC[c_rawFibre; C_MEM_SEP] THEN ASM_MESON_TAC[]]);;
let () = Printf.printf "[TUPLE CHECK] C_RAWFIBRE_FROM_CLOSED\n%!";;
let C_RAWFIBRE_FROM_CLOSED = prove
 (`!C w k is phi l m i. SetTheoryCore (C:A set_core) /\ c_isClosedTuple C w k is phi l
    ==> c_rawFibre C w k is phi m i = c_sep C (c_app C (l m) i)
       (\x. !y. c_isClosedTuple C w k is phi y ==> c_mem C x (c_app C (y m) i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC C_EXT THEN EXISTS_TAC `C:A set_core` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
  SUBGOAL_THEN `?l. c_isClosedTuple (C:A set_core) w k is phi l` ASSUME_TAC THENL
  [ASM_MESON_TAC[]; ASM_SIMP_TAC[C_RAWFIBRE_SPEC; C_MEM_SEP] THEN ASM_MESON_TAC[]]);;
let c_lfpTuple = new_definition
 `c_lfpTuple (C:A set_core) w k is phi m =
   if (?l. c_isClosedTuple C w k is phi l) then
     c_famOf C (\i. c_dropTo C (c_strictU C w) (c_rawFibre C w k is phi m i)) (is m)
   else c_famOf C (\i. c_empty C) (is m)`;;
let () = Printf.printf "[TUPLE CHECK] C_LFPTUPLE_FROM_CLOSED\n%!";;
let C_LFPTUPLE_FROM_CLOSED = prove
 (`!C w k is phi l m. SetTheoryCore (C:A set_core) /\ c_isClosedTuple C w k is phi l
    ==> c_lfpTuple C w k is phi m = c_famOf C (\i. c_dropTo C (c_strictU C w)
       (c_sep C (c_app C (l m) i) (\x. !y. c_isClosedTuple C w k is phi y ==> c_mem C x (c_app C (y m) i)))) (is m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN `?l. c_isClosedTuple (C:A set_core) w k is phi l` ASSUME_TAC THENL
  [ASM_MESON_TAC[]; ASM_SIMP_TAC[c_lfpTuple; C_RAWFIBRE_FROM_CLOSED]]);;
let () = Printf.printf "[TUPLE CHECK] C_FORALL_OF_MEM_APP_LFPTUPLE\n%!";;
let C_FORALL_OF_MEM_APP_LFPTUPLE = prove
 (`!C w k is phi m i x. SetTheoryCore (C:A set_core) /\ (?l. c_isClosedTuple C w k is phi l) /\
    c_mem C i (is m) /\ c_mem C x (c_app C (c_lfpTuple C w k is phi m) i)
    ==> !y. c_isClosedTuple C w k is phi y ==> c_mem C x (c_app C (y m) i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?l. c_isClosedTuple (C:A set_core) w k is phi l` ASSUME_TAC THENL
  [ASM_MESON_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `c_mem (C:A set_core) x (c_app C (c_lfpTuple C w k is phi m) i)` THEN
  ASM_SIMP_TAC[c_lfpTuple; C_APP_FAMOF; c_dropTo] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[C_NOT_MEM_EMPTY; C_RAWFIBRE_SPEC]);;
let () = Printf.printf "[TUPLE CHECK] C_SUBSET_APP_LFPTUPLE\n%!";;
let C_SUBSET_APP_LFPTUPLE = prove
 (`!C w k is phi m i y. SetTheoryCore (C:A set_core) /\ (?l. c_isClosedTuple C w k is phi l) /\
    m < k /\ c_mem C i (is m) /\ c_mem C y (c_strictU C w) /\
    (!x. c_isClosedTuple C w k is phi x ==> c_subset C y (c_app C (x m) i))
    ==> c_subset C y (c_app C (c_lfpTuple C w k is phi m) i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?l. c_isClosedTuple (C:A set_core) w k is phi l`
    (X_CHOOSE_THEN `bound:num->A` ASSUME_TAC) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `c_lfpTuple (C:A set_core) w k is phi m = c_famOf C (\i. c_dropTo C (c_strictU C w)
    (c_sep C (c_app C (bound m) i) (\x. !y. c_isClosedTuple C w k is phi y ==> c_mem C x (c_app C (y m) i)))) (is m)` SUBST1_TAC THENL
  [ASM_MESON_TAC[C_LFPTUPLE_FROM_CLOSED]; ALL_TAC] THEN
  ASM_SIMP_TAC[C_APP_FAMOF] THEN MATCH_MP_TAC C_SUBSET_DROPTO THEN
  EXISTS_TAC `c_app (C:A set_core) ((bound:num->A) m) i` THEN
  ASM_SIMP_TAC[C_STRICTU_DROP_CLOSED; C_SEP_SUBSET] THEN CONJ_TAC THENL
  [ASM_MESON_TAC[c_isClosedTuple; c_inTupleSpace; C_FAMSPACE_APP];
   ASM_SIMP_TAC[c_subset; C_MEM_SEP] THEN ASM_MESON_TAC[c_subset]]);;
let () = Printf.printf "[TUPLE CHECK] C_LFPTUPLE_LE\n%!";;
let C_LFPTUPLE_LE = prove
 (`!C w k is phi x. SetTheoryCore (C:A set_core) /\ c_isClosedTuple C w k is phi x
    ==> c_tupleLe C k is (c_lfpTuple C w k is phi) x`,
  REWRITE_TAC[c_tupleLe; c_famLe; c_subset] THEN MESON_TAC[C_FORALL_OF_MEM_APP_LFPTUPLE]);;
let () = Printf.printf "[TUPLE CHECK] C_LFPTUPLE_MEM\n%!";;
let C_LFPTUPLE_MEM = prove
 (`!C w k is phi. SetTheoryCore (C:A set_core) ==> c_inTupleSpace C w k is (c_lfpTuple C w k is phi)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_inTupleSpace] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  REWRITE_TAC[c_lfpTuple] THEN COND_CASES_TAC THEN MATCH_MP_TAC C_FAMOF_MEM_FAMSPACE THEN
  ASM_SIMP_TAC[C_DROPTO_MEM; C_EMPTY_MEM_STRICTU]);;
let () = Printf.printf "[TUPLE CHECK] C_LFPTUPLE_CLOSED\n%!";;
let C_LFPTUPLE_CLOSED = prove
 (`!C w k is phi. SetTheoryCore (C:A set_core) /\ (?l. c_isClosedTuple C w k is phi l) /\
    c_monoTuple C w k is phi /\ c_mapsTuple C w k is phi
    ==> c_tupleLe C k is (phi (c_lfpTuple C w k is phi)) (c_lfpTuple C w k is phi)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?l. c_isClosedTuple (C:A set_core) w k is phi l` ASSUME_TAC THENL
  [ASM_MESON_TAC[]; ALL_TAC] THEN REWRITE_TAC[c_tupleLe; c_famLe] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC C_SUBSET_APP_LFPTUPLE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
  [ASM_MESON_TAC[c_mapsTuple; C_LFPTUPLE_MEM; c_inTupleSpace; C_FAMSPACE_APP];
   X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN MATCH_MP_TAC C_SUBSET_TRANS THEN
   EXISTS_TAC `c_app (C:A set_core) ((phi:(num->A)->num->A) x m) i` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[c_monoTuple; C_LFPTUPLE_MEM; C_LFPTUPLE_LE; c_isClosedTuple; c_tupleLe; c_famLe];
    ASM_MESON_TAC[c_isClosedTuple; c_tupleLe; c_famLe]]]);;
let () = Printf.printf "[TUPLE CHECK] C_LFPTUPLE_FIXED\n%!";;
let C_LFPTUPLE_FIXED = prove
 (`!C w k is phi. SetTheoryCore (C:A set_core) /\ (?l. c_isClosedTuple C w k is phi l) /\
    c_monoTuple C w k is phi /\ c_mapsTuple C w k is phi
    ==> c_tupleLe C k is (c_lfpTuple C w k is phi) (phi (c_lfpTuple C w k is phi))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC C_LFPTUPLE_LE THEN
  ASM_REWRITE_TAC[c_isClosedTuple] THEN ASM_MESON_TAC[C_LFPTUPLE_MEM; C_LFPTUPLE_CLOSED; c_mapsTuple; c_monoTuple]);;
let () = Printf.printf "[TUPLE CHECK] C_APP_LFPTUPLE_EQ\n%!";;
let C_APP_LFPTUPLE_EQ = prove
 (`!C w k is phi m i. SetTheoryCore (C:A set_core) /\ (?l. c_isClosedTuple C w k is phi l) /\
    c_monoTuple C w k is phi /\ c_mapsTuple C w k is phi /\ m < k /\ c_mem C i (is m)
    ==> c_app C (phi (c_lfpTuple C w k is phi) m) i = c_app C (c_lfpTuple C w k is phi m) i`,
  MESON_TAC[C_SUBSET_ANTISYM; C_LFPTUPLE_CLOSED; C_LFPTUPLE_FIXED; c_tupleLe; c_famLe]);;
let () = Printf.printf "[TUPLE CHECK] C_LFPTUPLE_EQ\n%!";;
let C_LFPTUPLE_EQ = prove
 (`!C w k is phi m. SetTheoryCore (C:A set_core) /\ (?l. c_isClosedTuple C w k is phi l) /\
    c_monoTuple C w k is phi /\ c_mapsTuple C w k is phi /\ m < k
    ==> phi (c_lfpTuple C w k is phi) m = c_lfpTuple C w k is phi m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC C_FAMSPACEIN_EXT THEN EXISTS_TAC `C:A set_core` THEN
  EXISTS_TAC `c_strictU (C:A set_core) w` THEN EXISTS_TAC `(is:num->A) m` THEN
  ASM_MESON_TAC[C_LFPTUPLE_MEM; c_mapsTuple; c_inTupleSpace; c_famSpace; C_APP_LFPTUPLE_EQ]);;
let c_sepTuple = new_definition
 `c_sepTuple (C:A set_core) w k is phi p m = c_famOf C (\i. c_dropTo C (c_strictU C w)
    (c_sep C (c_app C (c_lfpTuple C w k is phi m) i) (p m i))) (is m)`;;
let () = Printf.printf "[TUPLE CHECK] C_SEPTUPLE_MEM\n%!";;
let C_SEPTUPLE_MEM = prove
 (`!C w k is phi p. SetTheoryCore (C:A set_core) ==> c_inTupleSpace C w k is (c_sepTuple C w k is phi p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_inTupleSpace; c_sepTuple] THEN
  ASM_SIMP_TAC[C_FAMOF_MEM_FAMSPACE; C_DROPTO_MEM; C_EMPTY_MEM_STRICTU]);;
let () = Printf.printf "[TUPLE CHECK] C_MEM_APP_SEPTUPLE_IMP\n%!";;
let C_MEM_APP_SEPTUPLE_IMP = prove
 (`!C w k is phi p m i y. SetTheoryCore (C:A set_core) /\ c_mem C i (is m) /\
    c_mem C y (c_app C (c_sepTuple C w k is phi p m) i)
    ==> c_mem C y (c_app C (c_lfpTuple C w k is phi m) i) /\ p m i y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `c_mem (C:A set_core) y (c_app C (c_sepTuple C w k is phi p m) i)` THEN
  ASM_SIMP_TAC[c_sepTuple; C_APP_FAMOF; c_dropTo] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[C_MEM_SEP; C_NOT_MEM_EMPTY]);;
let () = Printf.printf "[TUPLE CHECK] C_SEPTUPLE_LE\n%!";;
let C_SEPTUPLE_LE = prove
 (`!C w k is phi p. SetTheoryCore (C:A set_core)
    ==> c_tupleLe C k is (c_sepTuple C w k is phi p) (c_lfpTuple C w k is phi)`,
  REWRITE_TAC[c_tupleLe; c_famLe; c_subset] THEN MESON_TAC[C_MEM_APP_SEPTUPLE_IMP]);;
let () = Printf.printf "[TUPLE CHECK] C_LFPTUPLE_INDUCTION\n%!";;
let C_LFPTUPLE_INDUCTION = prove
 (`!C w k is phi p. SetTheoryCore (C:A set_core) /\ (?l. c_isClosedTuple C w k is phi l) /\
    c_monoTuple C w k is phi /\ c_mapsTuple C w k is phi /\
    (!m i x. m < k /\ c_mem C i (is m) /\ c_mem C x (c_app C (phi (c_sepTuple C w k is phi p) m) i) ==> p m i x)
    ==> !m i x. m < k /\ c_mem C i (is m) /\ c_mem C x (c_app C (c_lfpTuple C w k is phi m) i) ==> p m i x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `c_isClosedTuple (C:A set_core) w k is phi (c_sepTuple C w k is phi p)` ASSUME_TAC THENL
  [REWRITE_TAC[c_isClosedTuple] THEN ASM_SIMP_TAC[C_SEPTUPLE_MEM] THEN REWRITE_TAC[c_tupleLe; c_famLe] THEN
   X_GEN_TAC `m:num` THEN DISCH_TAC THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
   CONV_TAC (RAND_CONV (REWRITE_CONV [c_sepTuple])) THEN
   ASM_SIMP_TAC[C_APP_FAMOF] THEN MATCH_MP_TAC C_SUBSET_DROPTO THEN
   EXISTS_TAC `c_app (C:A set_core) (c_lfpTuple C w k is phi m) i` THEN
   ASM_SIMP_TAC[C_STRICTU_DROP_CLOSED; C_SEP_SUBSET] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[C_FAMSPACE_APP; C_LFPTUPLE_MEM; c_inTupleSpace];
    ASM_MESON_TAC[C_FAMSPACE_APP; C_SEPTUPLE_MEM; c_mapsTuple; c_inTupleSpace];
    REWRITE_TAC[c_subset] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[C_MEM_SEP] THEN
    SUBGOAL_THEN `c_tupleLe (C:A set_core) k is (phi (c_sepTuple C w k is phi p)) (phi (c_lfpTuple C w k is phi))` ASSUME_TAC THENL
    [ASM_MESON_TAC[c_monoTuple; C_SEPTUPLE_MEM; C_LFPTUPLE_MEM; C_SEPTUPLE_LE];
     ASM_MESON_TAC[C_LFPTUPLE_CLOSED; c_tupleLe; c_famLe; c_subset]]];
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   SUBGOAL_THEN `c_tupleLe (C:A set_core) k is (c_lfpTuple C w k is phi) (c_sepTuple C w k is phi p)` ASSUME_TAC THENL
   [ASM_MESON_TAC[C_LFPTUPLE_LE];
    ASM_MESON_TAC[C_MEM_APP_SEPTUPLE_IMP; c_tupleLe; c_famLe; c_subset]]]);;
let () = Printf.printf "[TUPLE CHECK] C_ISCLOSEDTUPLE_CONGR\n%!";;
let C_ISCLOSEDTUPLE_CONGR = prove
 (`!C w k is js phi psi. (!m. m < k ==> is m = js m) /\
    (!x m. c_inTupleSpace (C:A set_core) w k is x /\ m < k ==> phi x m = psi x m)
    ==> !x. c_isClosedTuple C w k is phi x <=> c_isClosedTuple C w k js psi x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:num->A` THEN
  SUBGOAL_THEN `c_inTupleSpace (C:A set_core) w k is x <=> c_inTupleSpace C w k js x` ASSUME_TAC THENL
  [REWRITE_TAC[c_inTupleSpace] THEN ASM_MESON_TAC[];
   REWRITE_TAC[c_isClosedTuple; c_tupleLe] THEN ASM_MESON_TAC[]]);;
let () = Printf.printf "[TUPLE CHECK] C_LFPTUPLE_CONGR\n%!";;
let C_LFPTUPLE_CONGR = prove
 (`!C w k is js phi psi m. SetTheoryCore (C:A set_core) /\ (!m. m < k ==> is m = js m) /\
    (!x m. c_inTupleSpace C w k is x /\ m < k ==> phi x m = psi x m) /\ m < k
    ==> c_lfpTuple C w k is phi m = c_lfpTuple C w k js psi m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. c_isClosedTuple (C:A set_core) w k is phi x <=> c_isClosedTuple C w k js psi x` ASSUME_TAC THENL
  [MATCH_MP_TAC C_ISCLOSEDTUPLE_CONGR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(?l. c_isClosedTuple (C:A set_core) w k is phi l) <=> (?l. c_isClosedTuple C w k js psi l)` ASSUME_TAC THENL
  [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `?l. c_isClosedTuple (C:A set_core) w k is phi l` THENL
  [SUBGOAL_THEN `?l. c_isClosedTuple (C:A set_core) w k js psi l` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
   ASM_SIMP_TAC[c_lfpTuple] THEN MATCH_MP_TAC C_FAMOF_CONGR THEN ASM_REWRITE_TAC[] THEN
   X_GEN_TAC `i:A` THEN DISCH_TAC THEN AP_TERM_TAC THEN
   MATCH_MP_TAC C_EXT THEN EXISTS_TAC `C:A set_core` THEN ASM_SIMP_TAC[C_RAWFIBRE_SPEC];
   ASM_SIMP_TAC[c_lfpTuple] THEN ASM_MESON_TAC[]]);;

let tuple_theorems = [
  "C_TUPLELE_REFL", C_TUPLELE_REFL;
  "C_TUPLELE_TRANS", C_TUPLELE_TRANS;
  "C_RAWFIBRE_SPEC", C_RAWFIBRE_SPEC;
  "C_RAWFIBRE_FROM_CLOSED", C_RAWFIBRE_FROM_CLOSED;
  "C_LFPTUPLE_FROM_CLOSED", C_LFPTUPLE_FROM_CLOSED;
  "C_FORALL_OF_MEM_APP_LFPTUPLE", C_FORALL_OF_MEM_APP_LFPTUPLE;
  "C_SUBSET_APP_LFPTUPLE", C_SUBSET_APP_LFPTUPLE;
  "C_LFPTUPLE_LE", C_LFPTUPLE_LE;
  "C_LFPTUPLE_MEM", C_LFPTUPLE_MEM;
  "C_LFPTUPLE_CLOSED", C_LFPTUPLE_CLOSED;
  "C_LFPTUPLE_FIXED", C_LFPTUPLE_FIXED;
  "C_APP_LFPTUPLE_EQ", C_APP_LFPTUPLE_EQ;
  "C_LFPTUPLE_EQ", C_LFPTUPLE_EQ;
  "C_SEPTUPLE_MEM", C_SEPTUPLE_MEM;
  "C_MEM_APP_SEPTUPLE_IMP", C_MEM_APP_SEPTUPLE_IMP;
  "C_SEPTUPLE_LE", C_SEPTUPLE_LE;
  "C_LFPTUPLE_INDUCTION", C_LFPTUPLE_INDUCTION;
  "C_ISCLOSEDTUPLE_CONGR", C_ISCLOSEDTUPLE_CONGR;
  "C_LFPTUPLE_CONGR", C_LFPTUPLE_CONGR;
];;
let () =
  assert (List.length (axioms ()) = 3);
  List.iter (fun (name,th) -> if not (hyp th = []) then failwith ("Open theorem: " ^ name)) tuple_theorems;
  Printf.printf "TUPLE AUDIT: %d closed theorems; standard HOL axioms only\n%!" (List.length tuple_theorems);;
