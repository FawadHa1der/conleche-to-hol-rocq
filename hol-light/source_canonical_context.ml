(* Concrete member-hole types extracted from the actual source
   lookup and specialization, with exact reversed context equality. *)
open Con_leche;;
open Source_syntax;;
open Source_nest_context;;
open Source_hole_telescope;;
open Source_variable_context;;
open Source_canonical_parameters;;
open Source_hole_annotations;;
let SOURCE_CANONICAL_HOLE_TYPES = new_definition
 `source_canonicalHoleTypes ctx holes=source_readFields(source_ctxNumParams ctx)(MAP source_fvarTypeD holes)`;;
let SOURCE_READ_FIELDS_APPEND = prove
 (`!xs ys d. source_readFields d(APPEND xs ys)=
   APPEND(source_readFields d xs)(source_readFields(d+LENGTH xs)ys)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;SOURCE_READ_FIELDS;LENGTH;ADD_CLAUSES]);;
let SOURCE_NTH_OPTION_MAP = prove
 (`!xs:A list. !f:A->B. !i. source_nthOption(MAP f xs)i=source_optionMap f(source_nthOption xs i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH_MAP] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[SOURCE_OPTION_MAP;EL_MAP]);;
let SOURCE_CANONICAL_HOLE_CONTEXT = prove
 (`!ctx holes. LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx ==>
   source_variableContext(APPEND(source_ctxParams ctx)holes)=
   REVERSE(APPEND(source_readFields 0(MAP source_fvarTypeD(source_ctxParams ctx)))(source_canonicalHoleTypes ctx holes))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_VARIABLE_CONTEXT;MAP_APPEND;SOURCE_READ_FIELDS_APPEND;LENGTH_MAP;ADD_CLAUSES;SOURCE_CANONICAL_HOLE_TYPES]);;
let SOURCE_CANONICAL_HOLE_LENGTH = prove
 (`!ctx holes. source_nestHoles ctx=SOME holes ==>
   LENGTH(source_canonicalHoleTypes ctx holes)=LENGTH(source_ctxNames ctx)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_HOLES;SOURCE_CANONICAL_HOLE_TYPES;SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP] THEN
  MESON_TAC[SOURCE_OPTION_MAPM_LENGTH;LENGTH_LIST_OF_SEQ]);;
let SOURCE_CANONICAL_HOLE_AT = prove
 (`!ctx holes m. LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx /\ source_boundVariables(source_ctxParams ctx) /\
   source_nestHoles ctx=SOME holes /\ m<LENGTH(source_ctxNames ctx) /\
   (!cv caps. source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon)=SOME(CIIndAll cv caps) ==> source_fvarRange(cv_type cv)=0) ==>
   ?cv caps ty. source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon)=SOME(CIIndAll cv caps) /\
   source_instPisWith(source_nestPhs(source_ctxNumParams ctx))(cv_type cv)=SOME ty /\
   source_nthOption(source_canonicalHoleTypes ctx holes)m=SOME(source_readAt(source_ctxNumParams ctx+m)ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`holes:kexpr list`;`m:num`] SOURCE_HOLE_ANNOTATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
   (X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`source_ctxParams ctx`;`cv_type cv`;`ty:kexpr`] SOURCE_CANONICAL_SPECIALIZED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[];STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC[`cv:constant_val`;`caps:ind_caps`;`source_eraseFVarTys ty`] THEN
  ASM_REWRITE_TAC[SOURCE_CANONICAL_HOLE_TYPES] THEN
  MATCH_MP_TAC SOURCE_READ_FIELDS_NTH THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP;SOURCE_FVAR_TYPE]);;
let source_canonical_context_theorems = [
 "SOURCE_READ_FIELDS_APPEND",SOURCE_READ_FIELDS_APPEND;
 "SOURCE_NTH_OPTION_MAP",SOURCE_NTH_OPTION_MAP;
 "SOURCE_CANONICAL_HOLE_CONTEXT",SOURCE_CANONICAL_HOLE_CONTEXT;
 "SOURCE_CANONICAL_HOLE_LENGTH",SOURCE_CANONICAL_HOLE_LENGTH;
 "SOURCE_CANONICAL_HOLE_AT",SOURCE_CANONICAL_HOLE_AT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CANONICAL CONTEXT VERIFIED] %s\n%!" name)source_canonical_context_theorems;;
