(* Every successful actual full declaration fold supplies the syntactic
   invariants of the six-slot checker. No block restrictions or semantic
   checker callbacks occur in these structural conclusions. *)
open Con_leche;;
open Source_full_decl_scope;;
open Source_declaration_iota_scope;;
open Source_structural_knot;;
let SOURCE_ACCEPTED_FOLD_SCOPES = prove
 (`!ds r pins out. source_checkFullFold r pins source_fullEmpty ds=INR out ==>
   source_envScoped(source_flattenEnv out) /\ source_rulesScoped(source_flattenEnv out) /\
   source_ruleRhsScoped(source_flattenEnv out) /\ source_projectionScoped(source_flattenEnv out)`,
  MESON_TAC[SOURCE_ACCEPTED_FOLD_DECL_SCOPE;SOURCE_ACCEPTED_FOLD_IOTA_SCOPE;SOURCE_FULL_FOLD_PROJECTION_SCOPE]);;
let SOURCE_ACCEPTED_FOLD_STRUCTURAL_KNOT = prove
 (`!ds r pins out mode fuel. source_checkFullFold r pins source_fullEmpty ds=INR out ==>
   source_callsShift(source_flattenEnv out)(source_pureKnot mode fuel) /\
   source_callsFrames(source_flattenEnv out)(source_pureKnot mode fuel)`,
  MESON_TAC[SOURCE_ACCEPTED_FOLD_SCOPES;SOURCE_STRUCTURAL_KNOT_SHIFT;SOURCE_STRUCTURAL_KNOT_FRAMES]);;
let SOURCE_ACCEPTED_FOLD_STRUCTURAL_CORE = prove
 (`!ds r pins out mode. source_checkFullFold r pins source_fullEmpty ds=INR out ==>
   source_callsShift(source_flattenEnv out)(source_core mode) /\
   source_callsFrames(source_flattenEnv out)(source_core mode)`,
  MESON_TAC[SOURCE_ACCEPTED_FOLD_SCOPES;SOURCE_STRUCTURAL_CORE]);;
let SOURCE_FORMERS_PROJECTION_SCOPE = prove
 (`!r env p isRec out cvs p1. source_projectionScoped env /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==> source_projectionScoped out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `env_tables out=env_tables env` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_TABLES];
    ASM_MESON_TAC[REWRITE_RULE[ENV_FINDPROJ] SOURCE_PROJECTION_SCOPED]]);;
let SOURCE_FORMERS_STRUCTURAL_SCOPES = prove
 (`!r env p isRec out cvs p1. source_envScoped env /\ source_rulesScoped env /\
   source_ruleRhsScoped env /\ source_projectionScoped env /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==>
   source_envScoped out /\ source_rulesScoped out /\ source_ruleRhsScoped out /\ source_projectionScoped out`,
  MESON_TAC[SOURCE_CHECK_BLOCK_INDS_DECL_SCOPE;SOURCE_BLOCK_INDS_IOTA_SCOPE;SOURCE_IOTA_SCOPED;SOURCE_FORMERS_PROJECTION_SCOPE]);;
let SOURCE_ACCEPTED_FORMERS_STRUCTURAL_CORE = prove
 (`!ds r pins base p isRec out cvs p1 mode.
   source_checkFullFold r pins source_fullEmpty ds=INR base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) ==>
   source_callsShift out(source_core mode) /\ source_callsFrames out(source_core mode)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_STRUCTURAL_CORE THEN
  MATCH_MP_TAC(SPECL[`r:source_calls`;`source_flattenEnv base`;`p:source_block_shape`;`isRec:bool`;
   `out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`]SOURCE_FORMERS_STRUCTURAL_SCOPES) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_ACCEPTED_FOLD_SCOPES]);;
let source_accepted_structural_theorems=[
 "SOURCE_ACCEPTED_FOLD_SCOPES",SOURCE_ACCEPTED_FOLD_SCOPES;
 "SOURCE_ACCEPTED_FOLD_STRUCTURAL_KNOT",SOURCE_ACCEPTED_FOLD_STRUCTURAL_KNOT;
 "SOURCE_ACCEPTED_FOLD_STRUCTURAL_CORE",SOURCE_ACCEPTED_FOLD_STRUCTURAL_CORE;
 "SOURCE_FORMERS_PROJECTION_SCOPE",SOURCE_FORMERS_PROJECTION_SCOPE;
 "SOURCE_FORMERS_STRUCTURAL_SCOPES",SOURCE_FORMERS_STRUCTURAL_SCOPES;
 "SOURCE_ACCEPTED_FORMERS_STRUCTURAL_CORE",SOURCE_ACCEPTED_FORMERS_STRUCTURAL_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ACCEPTED STRUCTURAL VERIFIED] %s\n%!" name)source_accepted_structural_theorems;;
