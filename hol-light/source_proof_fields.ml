(* Proof-only dependent fields have a unique fitting payload. This is the
   value-level agreement needed for a one-constructor large elimination. *)
open Con_leche;;
open Source_hole_spines;;
let SOURCE_PROOF_FIELDS = new_recursive_definition list_RECURSION
 `(!S cval env phi rho. source_proofFields S cval env phi rho [] <=> T) /\
  (!A fs S cval env phi rho. source_proofFields S cval env phi rho(CONS A fs) <=>
   st_mem S(interp S cval env A phi rho)(st_univ S 0) /\
   (!x. st_mem S x(interp S cval env A phi rho) ==> source_proofFields S cval env phi(vpush x rho)fs))`;;
let SOURCE_PROOF_FIELDS_UNIQUE = prove
 (`!fs S cval env phi rho xs ys. SetTheory S /\ source_proofFields S cval env phi rho fs /\
   source_spineFit S cval env phi rho fs xs /\ source_spineFit S cval env phi rho fs ys ==> xs=ys`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_SPINE_FIT] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  STRUCT_CASES_TAC(ISPEC `ys:V list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;SOURCE_PROOF_FIELDS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `a0:V=a0'` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[ST_MEM_UNIV_ZERO];ALL_TAC] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_proof_fields_theorems=["SOURCE_PROOF_FIELDS_UNIQUE",SOURCE_PROOF_FIELDS_UNIQUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROOF FIELDS VERIFIED] %s\n%!" name)source_proof_fields_theorems;;
