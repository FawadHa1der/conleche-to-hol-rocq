(* The two regimes of ConLeche/SetModel/Ops.lean. The universe argument
   is a natural number, as upstream; zero squashes to a truth value. *)

let c_truthVal = new_definition
 `c_truthVal (C:A set_core) p = if p then c_unit C else c_empty C`;;
let C_MEM_TRUTHVAL = prove
 (`!C p z. SetTheoryCore (C:A set_core)
    ==> (c_mem C z (c_truthVal C p) <=> p /\ z = c_pt C)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_truthVal] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[c_unit; C_MEM_SING; C_NOT_MEM_EMPTY]);;
let C_TRUTHVAL_IN_PROP = prove
 (`!C p. SetTheoryCore (C:A set_core) ==> c_mem C (c_truthVal C p) (c_prop C)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_truthVal] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[C_UNIT_MEM_PROP; C_EMPTY_MEM_PROP]);;

let c_piR = new_definition
 `c_piR (C:A set_core) v a b =
    if v = 0 then c_truthVal C (!x. c_mem C x a ==> ?y. c_mem C y (b x))
    else c_piSet C a b`;;
let c_lamR = new_definition
 `c_lamR (C:A set_core) v a f = if v = 0 then c_pt C else c_graph C f a`;;

let C_LAMR_MEM = prove
 (`!C v a b f. SetTheoryCore (C:A set_core) /\
     (!x. c_mem C x a ==> c_mem C (f x) (b x))
    ==> c_mem C (c_lamR C v a f) (c_piR C v a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_lamR; c_piR] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[C_MEM_TRUTHVAL] THEN
  ASM_MESON_TAC[C_GRAPH_MEM_PISET]);;

let () = Printf.printf "[MODEL CHECK] C_APP_MEM_PIR\n%!";;
let C_APP_MEM_PIR = prove
 (`!C v a b f x. SetTheoryCore (C:A set_core) /\
     c_mem C f (c_piR C v a b) /\ c_mem C x a /\
     (v = 0 ==> !z. c_mem C z a ==> c_mem C (b z) (c_prop C))
    ==> c_mem C (c_app C f x) (b x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (ASSUME `c_mem (C:A set_core) f (c_piR C v a b)`) THEN
  REWRITE_TAC[c_piR] THEN COND_CASES_TAC THENL
  [ASM_SIMP_TAC[C_MEM_TRUTHVAL] THEN
   DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
   ASM_SIMP_TAC[C_APP_PT] THEN ASM_MESON_TAC[C_MEM_PROP];
   ASM_MESON_TAC[C_APP_MEM_PISET]]);;

let C_LAMR_ETA = prove
 (`!C v a b f. SetTheoryCore (C:A set_core) /\ c_mem C f (c_piR C v a b)
    ==> c_lamR C v a (\x. c_app C f x) = f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (ASSUME `c_mem (C:A set_core) f (c_piR C v a b)`) THEN
  REWRITE_TAC[c_piR; c_lamR] THEN COND_CASES_TAC THENL
  [ASM_SIMP_TAC[C_MEM_TRUTHVAL] THEN MESON_TAC[];
   ASM_MESON_TAC[C_GRAPH_APP_EQ]]);;

let c_propN = new_definition
 `c_propN (C:A set_core) a b = if (!x. c_mem C x a ==> c_mem C (b x) (c_prop C)) then 0 else SUC 0`;;
let c_ptN = new_definition
 `c_ptN (C:A set_core) a f = if (!x. c_mem C x a ==> f x = c_pt C) then 0 else SUC 0`;;
let c_piV = new_definition
 `c_piV (C:A set_core) a b = c_piR C (c_propN C a b) a b`;;
let c_lamV = new_definition
 `c_lamV (C:A set_core) a f = c_lamR C (c_ptN C a f) a f`;;

let C_PROPN_ZERO = prove
 (`!C a b. c_propN (C:A set_core) a b = 0 <=> !x. c_mem C x a ==> c_mem C (b x) (c_prop C)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c_propN] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_SUC]);;
let C_PTN_ZERO = prove
 (`!C a f. c_ptN (C:A set_core) a f = 0 <=> !x. c_mem C x a ==> f x = c_pt C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c_ptN] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_SUC]);;

let () = Printf.printf "[MODEL CHECK] C_APP_LAMV\n%!";;
let C_APP_LAMV = prove
 (`!C a f x. SetTheoryCore (C:A set_core) /\ c_mem C x a
    ==> c_app C (c_lamV C a f) x = f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_lamV; c_lamR] THEN
  COND_CASES_TAC THENL
  [ASM_SIMP_TAC[C_APP_PT] THEN ASM_MESON_TAC[C_PTN_ZERO];
   ASM_SIMP_TAC[C_APP_GRAPH]]);;

let C_APP_MEM_PIV = prove
 (`!C a b f x. SetTheoryCore (C:A set_core) /\
     c_mem C f (c_piV C a b) /\ c_mem C x a
    ==> c_mem C (c_app C f x) (b x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c_piV] THEN STRIP_TAC THEN
  MATCH_MP_TAC (ISPECL [`C:A set_core`; `c_propN (C:A set_core) a b`;
    `a:A`; `b:A->A`; `f:A`; `x:A`] C_APP_MEM_PIR) THEN
  ASM_REWRITE_TAC[C_PROPN_ZERO]);;

(* Under the typing premise, the two ways of reading the regime agree.
   The premise is essential: arbitrary sets are not all types. *)
let () = Printf.printf "[MODEL CHECK] C_REGIME_AGREEMENT\n%!";;
let C_REGIME_AGREEMENT = prove
 (`!C a b f. SetTheoryCore (C:A set_core) /\
     (!x. c_mem C x a ==> c_mem C (f x) (b x)) /\
     (!x. c_mem C x a ==> c_isTy C (b x))
    ==> (c_ptN C a f = 0 <=> c_propN C a b = 0)`,
  REWRITE_TAC[C_PTN_ZERO; C_PROPN_ZERO; C_IS_TY; C_STRICT] THEN
  MESON_TAC[C_MEM_PROP]);;

let C_LAMV_MEM = prove
 (`!C a b f. SetTheoryCore (C:A set_core) /\
     (!x. c_mem C x a ==> c_mem C (f x) (b x)) /\
     (!x. c_mem C x a ==> c_isTy C (b x))
    ==> c_mem C (c_lamV C a f) (c_piV C a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `c_lamV (C:A set_core) a f = c_lamR C (c_propN C a b) a f`
    SUBST1_TAC THENL
  [REWRITE_TAC[c_lamV; c_lamR] THEN
   SUBGOAL_THEN `(c_ptN (C:A set_core) a f = 0 <=> c_propN C a b = 0)` SUBST1_TAC THENL
   [MATCH_MP_TAC C_REGIME_AGREEMENT THEN ASM_REWRITE_TAC[]; REFL_TAC];
   REWRITE_TAC[c_piV] THEN MATCH_MP_TAC C_LAMR_MEM THEN ASM_REWRITE_TAC[]]);;

let C_LAMV_ETA = prove
 (`!C a b f. SetTheoryCore (C:A set_core) /\ c_mem C f (c_piV C a b) /\
     (!x. c_mem C x a ==> c_isTy C (b x))
    ==> c_lamV C a (\x. c_app C f x) = f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_lamV; c_lamR] THEN
  SUBGOAL_THEN
    `(c_ptN (C:A set_core) a (\x. c_app C f x) = 0 <=> c_propN C a b = 0)`
    SUBST1_TAC THENL
  [MATCH_MP_TAC C_REGIME_AGREEMENT THEN ASM_MESON_TAC[C_APP_MEM_PIV];
   REWRITE_TAC[GSYM c_lamR] THEN MATCH_MP_TAC (ISPECL [`C:A set_core`;
     `c_propN (C:A set_core) a b`; `a:A`; `b:A->A`; `f:A`] C_LAMR_ETA) THEN
   ASM_REWRITE_TAC[GSYM c_piV]]);;

let () =
  let expected = [ETA_AX; SELECT_AX; INFINITY_AX] in
  assert (List.length (axioms ()) = List.length expected);
  assert (List.for_all (fun ax -> List.exists
    (fun trusted -> aconv (concl ax) (concl trusted)) expected) (axioms ()));
  List.iter (fun (n,th) -> assert (hyp th = []);
    Printf.printf "[MODEL VERIFIED] %s: %s\n%!" n (string_of_thm th))
    ["C_APP_MEM_PIR",C_APP_MEM_PIR; "C_LAMR_ETA",C_LAMR_ETA;
     "C_APP_LAMV",C_APP_LAMV; "C_APP_MEM_PIV",C_APP_MEM_PIV;
     "C_REGIME_AGREEMENT",C_REGIME_AGREEMENT;
     "C_LAMV_MEM",C_LAMV_MEM; "C_LAMV_ETA",C_LAMV_ETA];;
