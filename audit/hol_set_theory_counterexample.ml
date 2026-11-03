(* Load after Con_leche, or after its unchanged SET_THEORY definition.
   No additional axioms are introduced by this audit. *)

let AUDIT_SET_THEORY_IMP_FALSE = prove
 (`!S. SetTheory S ==> F`,
  GEN_TAC THEN REWRITE_TAC[SET_THEORY] THEN
  DISCH_THEN (fun th ->
    let clauses = CONJUNCTS th in
    MP_TAC (SPEC `st_pt S` (List.nth clauses 8)) THEN
    MP_TAC (List.nth clauses 9) THEN
    MP_TAC (SPEC `0` (List.nth clauses 10))) THEN
  MESON_TAC[]);;

let AUDIT_NO_SET_THEORY = prove
 (`~(?S. SetTheory S)`,
  MESON_TAC[AUDIT_SET_THEORY_IMP_FALSE]);;

let () =
  assert (hyp AUDIT_NO_SET_THEORY = []);
  assert (concl AUDIT_NO_SET_THEORY = `~(?S. SetTheory S)`);
  assert (List.length (axioms ()) = 3);
  Printf.printf "\nAUDIT_SET_THEORY_IMP_FALSE: %s\n"
    (string_of_thm AUDIT_SET_THEORY_IMP_FALSE);
  Printf.printf "AUDIT_NO_SET_THEORY: %s\n"
    (string_of_thm AUDIT_NO_SET_THEORY);
  Printf.printf "AUDIT_AXIOM_COUNT: %d\n%!" (List.length (axioms ()));;
