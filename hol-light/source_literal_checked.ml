(* Full inference checks each literal in the executable term. Free-variable
   annotations are excluded here; closed raw declarations have none. *)
open Con_leche;;
open Source_resolution_fold_services;;
let SOURCE_TERM_LITERALS = new_recursive_definition expr_RECURSION
 `(!P i. source_termLiterals P(EBVar i) <=> T) /\
  (!P i ty. source_termLiterals P(EFVar i ty) <=> T) /\
  (!P u. source_termLiterals P(ESort u) <=> T) /\
  (!P n us. source_termLiterals P(EConst n us) <=> T) /\
  (!P a b. source_termLiterals P(EApp a b) <=> source_termLiterals P a /\ source_termLiterals P b) /\
  (!P a b. source_termLiterals P(ELam a b) <=> source_termLiterals P a /\ source_termLiterals P b) /\
  (!P a b. source_termLiterals P(EForall a b) <=> source_termLiterals P a /\ source_termLiterals P b) /\
  (!P a b c. source_termLiterals P(ELet a b c) <=> source_termLiterals P a /\ source_termLiterals P b /\ source_termLiterals P c) /\
  (!P l. source_termLiterals P(ELit l) <=> P l) /\
  (!P n i e. source_termLiterals P(EProj n i e) <=> source_termLiterals P e)`;;
let SOURCE_LITERAL_GUARD = new_recursive_definition literal_RECURSION
 `(!env n. source_literalGuard env(LitNat n) <=> source_natLitSupported env) /\
  (!env s. source_literalGuard env(LitStr s) <=> source_strLitSupported env)`;;
let SOURCE_TERM_LITERALS_MONO = prove
 (`!e P Q. source_termLiterals P e /\ (!l. P l ==> Q l) ==> source_termLiterals Q e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TERM_LITERALS] THEN MESON_TAC[]);;
let SOURCE_TERM_LITERALS_RAW = prove
 (`!e env. ~source_hasFvar e /\ source_termLiterals(\l. ALL(source_resolved env)(source_literalNames l))e ==> source_literalsResolved env e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_HAS_FVAR_CLAUSES;SOURCE_TERM_LITERALS;SOURCE_LITERALS_RESOLVED] THEN MESON_TAC[]);;
let SOURCE_TERM_LITERALS_INST_REFLECT = prove
 (`!e P v k. source_termLiterals P(source_inst1 v k e) ==> source_termLiterals P e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INST1;SOURCE_TERM_LITERALS] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_INFER_BODY_LITERAL_GUARDS = prove
 (`!env r d e ty. (!d e ty. source_call_infer r env d e=INR ty ==> source_termLiterals(source_literalGuard env)e) /\
   source_inferFullBody r env d e=INR ty ==> source_termLiterals(source_literalGuard env)e`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_TERM_LITERALS] THEN
  STRIP_TAC THENL
   [ASM_MESON_TAC[SOURCE_INFER_APP_SUCCESS];
    ASM_MESON_TAC[SOURCE_INFER_LAM_SUCCESS;SOURCE_TERM_LITERALS_INST_REFLECT];
    ASM_MESON_TAC[SOURCE_INFER_PI_SUCCESS;SOURCE_TERM_LITERALS_INST_REFLECT];
    ASM_MESON_TAC[SOURCE_INFER_LET_SUCCESS;SOURCE_TERM_LITERALS_INST_REFLECT];
    UNDISCH_TAC `source_inferFullBody r env d(ELit a)=INR ty` THEN
    STRUCT_CASES_TAC(ISPEC `a:kliteral`(cases "kliteral")) THEN
    ASM_REWRITE_TAC[SOURCE_INFER_FULL_BODY;SOURCE_INFER_BODY;SOURCE_LITERAL_GUARD] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FAIL;distinctness "sum"];
    UNDISCH_TAC `source_inferFullBody r env d(EProj a0 a1 a2)=INR ty` THEN
    REWRITE_TAC[SOURCE_INFER_FULL_BODY;SOURCE_INFER_BODY;SOURCE_BIND_SUCCESS] THEN ASM_MESON_TAC[]]);;
let SOURCE_KNOT_LITERAL_GUARDS = prove
 (`!fuel mode env d e ty. source_call_infer(source_pureKnot mode fuel)env d e=INR ty ==>
   source_termLiterals(source_literalGuard env)e`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_KNOT_ZERO_NEVER_INFERS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_KNOT_INFER_SLOT] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_INFER_BODY_LITERAL_GUARDS THEN MAP_EVERY EXISTS_TAC[`source_pureKnot mode fuel`;`d:num`;`ty:kexpr`] THEN ASM_MESON_TAC[]);;
let SOURCE_CHECKED_CONSTANT_LITERAL_GUARDS = prove
 (`!mode env cv. source_checkConstantVal(source_core mode)env cv=INR T ==>
   source_termLiterals(source_literalGuard env)(cv_type cv)`,
  REWRITE_TAC[SOURCE_CHECK_CONSTANT_RUN;SOURCE_CORE] THEN MESON_TAC[SOURCE_KNOT_LITERAL_GUARDS]);;
let source_literal_checked_theorems=[
 "SOURCE_TERM_LITERALS_MONO",SOURCE_TERM_LITERALS_MONO;
 "SOURCE_TERM_LITERALS_RAW",SOURCE_TERM_LITERALS_RAW;
 "SOURCE_TERM_LITERALS_INST_REFLECT",SOURCE_TERM_LITERALS_INST_REFLECT;
 "SOURCE_INFER_BODY_LITERAL_GUARDS",SOURCE_INFER_BODY_LITERAL_GUARDS;
 "SOURCE_KNOT_LITERAL_GUARDS",SOURCE_KNOT_LITERAL_GUARDS;
 "SOURCE_CHECKED_CONSTANT_LITERAL_GUARDS",SOURCE_CHECKED_CONSTANT_LITERAL_GUARDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE LITERAL CHECKED VERIFIED] %s\n%!" name)source_literal_checked_theorems;;
