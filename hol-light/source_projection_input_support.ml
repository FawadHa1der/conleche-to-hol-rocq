(* Full inference checks projection tags through the actual projection table.
   Former installation leaves that table unchanged, so a tag cannot acquire
   support merely by naming one of the freshly installed former constants. *)
open Con_leche;;
open Source_literal_checked;;
let SOURCE_TERM_PROJECTIONS = new_recursive_definition expr_RECURSION
 `(!env i. source_termProjections env(EBVar i) <=> T) /\
  (!env i ty. source_termProjections env(EFVar i ty) <=> T) /\
  (!env u. source_termProjections env(ESort u) <=> T) /\
  (!env n us. source_termProjections env(EConst n us) <=> T) /\
  (!env a b. source_termProjections env(EApp a b) <=> source_termProjections env a /\ source_termProjections env b) /\
  (!env a b. source_termProjections env(ELam a b) <=> source_termProjections env a /\ source_termProjections env b) /\
  (!env a b. source_termProjections env(EForall a b) <=> source_termProjections env a /\ source_termProjections env b) /\
  (!env a b c. source_termProjections env(ELet a b c) <=> source_termProjections env a /\ source_termProjections env b /\ source_termProjections env c) /\
  (!env l. source_termProjections env(ELit l) <=> T) /\
  (!env n i e. source_termProjections env(EProj n i e) <=> source_resolved env n /\ source_termProjections env e)`;;
let SOURCE_TERM_PROJECTIONS_INST_REFLECT = prove
 (`!e env v k. source_termProjections env(source_inst1 v k e) ==> source_termProjections env e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INST1;SOURCE_TERM_PROJECTIONS] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_PROJECTION_TAG_PRIOR = prove
 (`!env out sn i e te ty. source_projectionNames env /\ env_tables out=env_tables env /\
   source_inferProjection out sn i e te=INR ty ==> source_resolved env sn`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`out:kenv`;`sn:kname`;`i:num`;`e:kexpr`;`te:kexpr`;`ty:kexpr`]SOURCE_PROJECTION_RUN) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SOURCE_RESOLVED] THEN
  ASM_MESON_TAC[SOURCE_PROJECTION_NAMES;ENV_FINDPROJ]);;
let SOURCE_INFER_BODY_PROJECTION_SUPPORT = prove
 (`!env out r d e ty. source_projectionNames env /\ env_tables out=env_tables env /\
   (!d e ty. source_call_infer r out d e=INR ty ==> source_termProjections env e) /\
   source_inferFullBody r out d e=INR ty ==> source_termProjections env e`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_TERM_PROJECTIONS] THEN
  STRIP_TAC THENL
   [ASM_MESON_TAC[SOURCE_INFER_APP_SUCCESS];
    ASM_MESON_TAC[SOURCE_INFER_LAM_SUCCESS;SOURCE_TERM_PROJECTIONS_INST_REFLECT];
    ASM_MESON_TAC[SOURCE_INFER_PI_SUCCESS;SOURCE_TERM_PROJECTIONS_INST_REFLECT];
    ASM_MESON_TAC[SOURCE_INFER_LET_SUCCESS;SOURCE_TERM_PROJECTIONS_INST_REFLECT];
    UNDISCH_TAC `source_inferFullBody r out d(EProj a0 a1 a2)=INR ty` THEN
    REWRITE_TAC[SOURCE_INFER_FULL_BODY;SOURCE_INFER_BODY;SOURCE_BIND_SUCCESS] THEN
    ASM_MESON_TAC[SOURCE_PROJECTION_TAG_PRIOR]]);;
let SOURCE_KNOT_PROJECTION_SUPPORT = prove
 (`!fuel mode env out d e ty. source_projectionNames env /\ env_tables out=env_tables env /\
   source_call_infer(source_pureKnot mode fuel)out d e=INR ty ==> source_termProjections env e`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_KNOT_ZERO_NEVER_INFERS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_KNOT_INFER_SLOT] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_INFER_BODY_PROJECTION_SUPPORT THEN
  MAP_EVERY EXISTS_TAC[`out:kenv`;`source_pureKnot mode fuel`;`d:num`;`ty:kexpr`] THEN ASM_MESON_TAC[]);;
let SOURCE_CHECKED_CONSTANT_PROJECTION_SUPPORT = prove
 (`!mode env out cv. source_projectionNames env /\ env_tables out=env_tables env /\
   source_checkConstantVal(source_core mode)out cv=INR T ==> source_termProjections env(cv_type cv)`,
  REWRITE_TAC[SOURCE_CHECK_CONSTANT_RUN;SOURCE_CORE] THEN MESON_TAC[SOURCE_KNOT_PROJECTION_SUPPORT]);;
let SOURCE_CHECKED_FORMER_PROJECTION_SUPPORT = prove
 (`!mode env p isRec out cvs p1 cv. source_projectionNames env /\
   source_checkBlockInds(source_core mode)env p isRec=INR(out,cvs,p1) /\
   source_checkConstantVal(source_core mode)out cv=INR T ==> source_termProjections env(cv_type cv)`,
  MESON_TAC[SOURCE_CHECKED_CONSTANT_PROJECTION_SUPPORT;SOURCE_BLOCK_INDS_TABLES]);;
let source_projection_input_support_theorems=[
 "SOURCE_TERM_PROJECTIONS_INST_REFLECT",SOURCE_TERM_PROJECTIONS_INST_REFLECT;
 "SOURCE_PROJECTION_TAG_PRIOR",SOURCE_PROJECTION_TAG_PRIOR;
 "SOURCE_INFER_BODY_PROJECTION_SUPPORT",SOURCE_INFER_BODY_PROJECTION_SUPPORT;
 "SOURCE_KNOT_PROJECTION_SUPPORT",SOURCE_KNOT_PROJECTION_SUPPORT;
 "SOURCE_CHECKED_CONSTANT_PROJECTION_SUPPORT",SOURCE_CHECKED_CONSTANT_PROJECTION_SUPPORT;
 "SOURCE_CHECKED_FORMER_PROJECTION_SUPPORT",SOURCE_CHECKED_FORMER_PROJECTION_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROJECTION INPUT SUPPORT VERIFIED] %s\n%!" name)source_projection_input_support_theorems;;
