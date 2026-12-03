(* The actual canonical parameter replacement preserves free-variable
   indices. Its checked output range therefore supplies exact bindings. *)
open Con_leche;;
open Source_target_parameter_bindings;;
open Source_target_params;;
open Source_nest_syntax;;
open Source_syntax;;
open Source_bound_variables;;
let SOURCE_TARGET_CANON_RANGE = prove
 (`!e vars. source_boundVariables vars ==>
   source_fvarRange(source_targetCanonParams vars e)=source_fvarRange e`,
  REWRITE_TAC[SOURCE_TARGET_CANON_PARAMS] THEN MATCH_MP_TAC expr_INDUCT THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_FVARRANGE];
    MAP_EVERY X_GEN_TAC[`i:num`;`ty:kexpr`] THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `a:kexpr` ASSUME_TAC)
     (ISPEC `source_nthOption(vars:kexpr list)i`(cases "option")) THEN
    ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_FVARRANGE] THEN
    SUBGOAL_THEN `?A. a=EFVar i A /\ source_frame i A /\ source_knownVariables vars A`
     (X_CHOOSE_THEN `A:kexpr` STRIP_ASSUME_TAC) THENL
     [MP_TAC(SPECL[`i:num`;`a:kexpr`](REWRITE_RULE[SOURCE_BOUND_VARIABLES]
       (ASSUME `source_boundVariables vars`))) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];
      ASM_REWRITE_TAC[SOURCE_FVARRANGE]];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_FVARRANGE];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_FVARRANGE];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_FVARRANGE] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_FVARRANGE] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_FVARRANGE] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_FVARRANGE] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_FVARRANGE];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_FVARRANGE] THEN MESON_TAC[]]);;
let SOURCE_TARGET_CANON_CHECKED_KNOWN = prove
 (`!vars e. source_boundVariables vars /\
   source_fvarRange(source_targetCanonParams vars e)<=LENGTH vars ==>
   source_knownVariables vars(source_targetCanonParams vars e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_TARGET_CANON_KNOWN THEN
  ASM_MESON_TAC[SOURCE_TARGET_CANON_RANGE]);;
let source_target_canonical_scope_theorems=[
 "SOURCE_TARGET_CANON_RANGE",SOURCE_TARGET_CANON_RANGE;
 "SOURCE_TARGET_CANON_CHECKED_KNOWN",SOURCE_TARGET_CANON_CHECKED_KNOWN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TARGET CANONICAL SCOPE VERIFIED] %s\n%!" name)source_target_canonical_scope_theorems;;
