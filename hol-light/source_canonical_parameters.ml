(* Actual annotated parameter variables and the source canonical
   placeholders specialize a closed former to the same closed annotation. *)
open Con_leche;;
open Source_syntax;;
open Source_nest_syntax;;
open Source_nest_context;;
open Source_target_params;;
open Source_bound_variables;;
open Source_canonical_erasure;;
let SOURCE_CANONICAL_PARAMETERS = prove
 (`!vars. source_boundVariables vars ==>
   MAP source_eraseFVarTys vars=source_nestPhs(LENGTH vars)`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_BOUND_VARIABLES] THEN DISCH_TAC THEN
  REWRITE_TAC[LIST_EQ;SOURCE_NEST_PHS;LENGTH_MAP;LENGTH_LIST_OF_SEQ] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EL_MAP;EL_LIST_OF_SEQ;LENGTH_LIST_OF_SEQ;I_THM] THEN
  SUBGOAL_THEN `?ty. EL i(vars:kexpr list)=EFVar i ty`
    (X_CHOOSE_THEN `ty:kexpr` SUBST1_TAC) THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS]]);;
let SOURCE_CANONICAL_SPECIALIZED = prove
 (`!vars cty ty. source_boundVariables vars /\ source_fvarRange cty=0 /\
   source_instPisWith vars cty=SOME ty ==>
   source_instPisWith(source_nestPhs(LENGTH vars))cty=SOME(source_eraseFVarTys ty) /\
   (!d. source_readAt d(source_eraseFVarTys ty)=source_readAt d ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`vars:kexpr list`;`cty:kexpr`] SOURCE_ERASE_SPECIALIZE) THEN
    ASM_SIMP_TAC[SOURCE_CANONICAL_PARAMETERS;SOURCE_ERASE_CLOSED;SOURCE_OPTION_MAP] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_READ_AT;SOURCE_ERASE_CLOSEN]]);;
let source_canonical_parameters_theorems = [
 "SOURCE_CANONICAL_PARAMETERS",SOURCE_CANONICAL_PARAMETERS;
 "SOURCE_CANONICAL_SPECIALIZED",SOURCE_CANONICAL_SPECIALIZED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CANONICAL PARAMETERS VERIFIED] %s\n%!" name)source_canonical_parameters_theorems;;
