(* Raw input support follows actual full inference plus the supported source
   annotations and projection table. No semantic typing inversion is used. *)
open Con_leche;;
open Source_infer_input_constants;;
open Source_literal_guard_names;;
open Source_literal_checked;;
open Source_projection_input_support;;
open Source_canonical_annotation_support;;
open Source_declaration_checks;;
open Source_knot;;
let SOURCE_INPUT_SUPPORT_COMPONENTS = prove
 (`!e env. source_termConstants env e /\ source_annotationsResolve env e /\
   source_termProjections env e /\ source_termLiterals(\l. ALL(source_resolved env)(source_literalNames l))e ==>
   source_constsResolve env e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_TERM_CONSTANTS;SOURCE_ANNOTATIONS_RESOLVE;SOURCE_TERM_PROJECTIONS;
    SOURCE_TERM_LITERALS;SOURCE_CONSTS_RESOLVE] THEN MESON_TAC[]);;
let SOURCE_KNOT_INPUT_RESOLVED = prove
 (`!fuel mode env d e ty. source_projectionNames env /\ source_annotationsResolve env e /\
   source_call_infer(source_pureKnot mode fuel)env d e=INR ty ==> source_constsResolve env e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_INPUT_SUPPORT_COMPONENTS THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_KNOT_CONSTANT_SUPPORT];
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL[`fuel:num`;`mode:source_mode`;`env:kenv`;`env:kenv`;`d:num`;`e:kexpr`;`ty:kexpr`]
      SOURCE_KNOT_PROJECTION_SUPPORT) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_TERM_LITERALS_MONO THEN EXISTS_TAC `source_literalGuard env` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_KNOT_LITERAL_GUARDS];
      X_GEN_TAC `lit:kliteral` THEN BETA_TAC THEN MATCH_ACCEPT_TAC(SPECL[`lit:kliteral`;`env:kenv`]SOURCE_LITERAL_GUARD_NAMES)]]);;
let SOURCE_CORE_INPUT_RESOLVED = prove
 (`!mode env d e ty. source_projectionNames env /\ source_annotationsResolve env e /\
   source_call_infer(source_core mode)env d e=INR ty ==> source_constsResolve env e`,
  REWRITE_TAC[SOURCE_CORE] THEN MESON_TAC[SOURCE_KNOT_INPUT_RESOLVED]);;
let source_full_input_resolution_theorems=[
 "SOURCE_INPUT_SUPPORT_COMPONENTS",SOURCE_INPUT_SUPPORT_COMPONENTS;
 "SOURCE_KNOT_INPUT_RESOLVED",SOURCE_KNOT_INPUT_RESOLVED;
 "SOURCE_CORE_INPUT_RESOLVED",SOURCE_CORE_INPUT_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FULL INPUT RESOLUTION VERIFIED] %s\n%!" name)source_full_input_resolution_theorems;;
