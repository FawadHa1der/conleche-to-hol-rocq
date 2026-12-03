(* Successful full inference visits every executable constant occurrence.
   Free-variable annotations are handled separately by their source bindings. *)
open Con_leche;;
open Source_lambda;;
open Source_declaration_checks;;
open Source_inference;;
open Source_infer_full_sound;;
open Source_syntax;;
open Source_knot;;
open Source_literal_checked;;
let SOURCE_TERM_CONSTANTS = new_recursive_definition expr_RECURSION
 `(!env i. source_termConstants env(EBVar i) <=> T) /\
  (!env i ty. source_termConstants env(EFVar i ty) <=> T) /\
  (!env u. source_termConstants env(ESort u) <=> T) /\
  (!env n us. source_termConstants env(EConst n us) <=> source_resolved env n) /\
  (!env a b. source_termConstants env(EApp a b) <=> source_termConstants env a /\ source_termConstants env b) /\
  (!env a b. source_termConstants env(ELam a b) <=> source_termConstants env a /\ source_termConstants env b) /\
  (!env a b. source_termConstants env(EForall a b) <=> source_termConstants env a /\ source_termConstants env b) /\
  (!env a b c. source_termConstants env(ELet a b c) <=> source_termConstants env a /\ source_termConstants env b /\ source_termConstants env c) /\
  (!env l. source_termConstants env(ELit l) <=> T) /\
  (!env n i e. source_termConstants env(EProj n i e) <=> source_termConstants env e)`;;
let SOURCE_TERM_CONSTANTS_INST_REFLECT = prove
 (`!e env v k. source_termConstants env(source_inst1 v k e) ==> source_termConstants env e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INST1;SOURCE_TERM_CONSTANTS] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_INFER_BODY_CONSTANT_SUPPORT = prove
 (`!env r d e ty. (!d e ty. source_call_infer r env d e=INR ty ==> source_termConstants env e) /\
   source_inferFullBody r env d e=INR ty ==> source_termConstants env e`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_TERM_CONSTANTS] THEN
  STRIP_TAC THENL
   [ASM_MESON_TAC[SOURCE_INFER_CONST_SUCCESS;SOURCE_RESOLVED;distinctness "option"];
    ASM_MESON_TAC[SOURCE_INFER_APP_SUCCESS];
    ASM_MESON_TAC[SOURCE_INFER_LAM_SUCCESS;SOURCE_TERM_CONSTANTS_INST_REFLECT];
    ASM_MESON_TAC[SOURCE_INFER_PI_SUCCESS;SOURCE_TERM_CONSTANTS_INST_REFLECT];
    ASM_MESON_TAC[SOURCE_INFER_LET_SUCCESS;SOURCE_TERM_CONSTANTS_INST_REFLECT];
    UNDISCH_TAC `source_inferFullBody r env d(EProj a0 a1 a2)=INR ty` THEN
    REWRITE_TAC[SOURCE_INFER_FULL_BODY;SOURCE_INFER_BODY;SOURCE_BIND_SUCCESS] THEN ASM_MESON_TAC[]]);;
let SOURCE_KNOT_CONSTANT_SUPPORT = prove
 (`!fuel mode env d e ty. source_call_infer(source_pureKnot mode fuel)env d e=INR ty ==>
   source_termConstants env e`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_KNOT_ZERO_NEVER_INFERS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_KNOT_INFER_SLOT] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_INFER_BODY_CONSTANT_SUPPORT THEN
  MAP_EVERY EXISTS_TAC[`source_pureKnot mode fuel`;`d:num`;`ty:kexpr`] THEN ASM_MESON_TAC[]);;
let source_infer_input_constants_theorems=[
 "SOURCE_TERM_CONSTANTS_INST_REFLECT",SOURCE_TERM_CONSTANTS_INST_REFLECT;
 "SOURCE_INFER_BODY_CONSTANT_SUPPORT",SOURCE_INFER_BODY_CONSTANT_SUPPORT;
 "SOURCE_KNOT_CONSTANT_SUPPORT",SOURCE_KNOT_CONSTANT_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INFER INPUT CONSTANTS VERIFIED] %s\n%!" name)source_infer_input_constants_theorems;;
