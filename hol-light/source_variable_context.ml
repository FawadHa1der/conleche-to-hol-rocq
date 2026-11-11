(* The canonical context of actual annotated source variables. Exact
   source indices become the reversed closed context entries. *)
open Con_leche;;
open Source_syntax;;
open Source_identity_reduction;;
open Source_block_telescope;;
open Source_hole_telescope;;
open Source_field_checked;;
open Source_binding_context;;
let SOURCE_KNOWN_VARIABLES = new_definition
 `source_knownVariables vars e <=> !i ty. MEM(i,ty)(source_fvarLeaves e) ==>
   source_nthOption vars i=SOME(EFVar i ty)`;;
let SOURCE_VARIABLE_CONTEXT = new_definition
 `source_variableContext vars=REVERSE(source_readFields 0(MAP source_fvarTypeD vars))`;;
let SOURCE_CONTEXT_LOOKUP_NTH = prove
 (`!Gamma i. ctx_lookup Gamma i=source_nthOption Gamma i`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ctx_lookup;SOURCE_NTH_OPTION;LENGTH;LT];ALL_TAC] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[ctx_lookup;SOURCE_NTH_OPTION_CONS;NOT_SUC;SUC_SUB1]);;
let SOURCE_READ_FIELDS_NTH = prove
 (`!fs d i A. source_nthOption fs i=SOME A ==>
   source_nthOption(source_readFields d fs)i=SOME(source_readAt(d+i)A)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option"];ALL_TAC] THEN
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS;SOURCE_READ_FIELDS;ADD_CLAUSES;injectivity "option"] THENL
   [MESON_TAC[];X_GEN_TAC `A:kexpr` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`SUC d`;`i:num`;`A:kexpr`]) THEN ASM_REWRITE_TAC[ADD_CLAUSES]]);;
let SOURCE_EL_REVERSE = prove
 (`!xs:A list. !i. i<LENGTH xs ==> EL(LENGTH xs-1-i)(REVERSE xs)=EL i xs`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH;LT];ALL_TAC] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH;REVERSE;SUC_SUB1;SUB_0;EL_APPEND;LENGTH_REVERSE;LT_REFL;SUB_REFL;EL;HD];ALL_TAC] THEN
  REWRITE_TAC[LENGTH;LT_SUC;SUC_SUB1;REVERSE;EL;TL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH(t:A list)-SUC i=LENGTH t-1-i` SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_SUB_ASSOC;ONE;ADD_CLAUSES];ALL_TAC] THEN
  ASM_SIMP_TAC[EL_APPEND;LENGTH_REVERSE;SOURCE_LAST_INDEX_BOUND]);;
let SOURCE_LOOKUP_REVERSE_NTH = prove
 (`!xs i A. source_nthOption xs i=SOME A ==>
   ctx_lookup(REVERSE xs)(LENGTH xs-1-i)=SOME A`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_CONTEXT_LOOKUP_NTH;SOURCE_NTH_OPTION;LENGTH_REVERSE;SOURCE_LAST_INDEX_BOUND;SOURCE_EL_REVERSE]);;
let SOURCE_VARIABLE_CONTEXT_LENGTH = prove
 (`!vars. LENGTH(source_variableContext vars)=LENGTH vars`,
  REWRITE_TAC[SOURCE_VARIABLE_CONTEXT;LENGTH_REVERSE;SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP]);;
let SOURCE_VARIABLE_EXACT_BINDINGS = prove
 (`!vars e. source_knownVariables vars e ==>
   source_exactBindings(LENGTH vars)(source_variableContext vars)e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_KNOWN_VARIABLES;SOURCE_EXACT_BINDINGS] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC[`i:num`;`ty:kexpr`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_nthOption(vars:kexpr list)i=SOME(EFVar i ty)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(MAP source_fvarTypeD vars)i=SOME ty` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`vars:kexpr list`;`i:num`;`EFVar i ty`] SOURCE_NTH_OPTION_RUN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_NTH_OPTION;LENGTH_MAP;EL_MAP;SOURCE_FVAR_TYPE];ALL_TAC] THEN
  MP_TAC(SPECL[`MAP source_fvarTypeD vars`;`0`;`i:num`;`ty:kexpr`] SOURCE_READ_FIELDS_NTH) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`source_readFields 0(MAP source_fvarTypeD vars)`;`i:num`;`source_readAt i ty`] SOURCE_LOOKUP_REVERSE_NTH) THEN
  ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP;SOURCE_VARIABLE_CONTEXT]);;
let source_variable_context_theorems = [
 "SOURCE_CONTEXT_LOOKUP_NTH",SOURCE_CONTEXT_LOOKUP_NTH;
 "SOURCE_READ_FIELDS_NTH",SOURCE_READ_FIELDS_NTH;
 "SOURCE_EL_REVERSE",SOURCE_EL_REVERSE;
 "SOURCE_LOOKUP_REVERSE_NTH",SOURCE_LOOKUP_REVERSE_NTH;
 "SOURCE_VARIABLE_CONTEXT_LENGTH",SOURCE_VARIABLE_CONTEXT_LENGTH;
 "SOURCE_VARIABLE_EXACT_BINDINGS",SOURCE_VARIABLE_EXACT_BINDINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE VARIABLE CONTEXT VERIFIED] %s\n%!" name)source_variable_context_theorems;;
