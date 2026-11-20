(* Retaining the actual annotated source bindings, rather than dropping an
   arbitrary semantic context, recovers the checked container key context. *)
open Con_leche;;
open Graded_context;;
open Source_bound_variables;;
open Source_known_variables;;
open Source_variable_context;;
open Source_hole_binding_scope;;
open Source_recursive_frame_shift;;
open Source_binding_context;;
let SOURCE_KNOWN_VARIABLE_PREFIX = prove
 (`!vars extra e. source_knownVariables(APPEND vars extra)e /\ source_frame(LENGTH vars)e ==>
   source_knownVariables vars e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_KNOWN_VARIABLES] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC[`i:num`;`ty:kexpr`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `i<LENGTH(vars:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME;SOURCE_LEAF_SCOPED];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_NTH_OPTION_APPEND_LEFT]);;
let SOURCE_BOUND_VARIABLE_PREFIX = prove
 (`!vars extra. source_boundVariables(APPEND vars extra) ==> source_boundVariables vars`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_BOUND_VARIABLES] THEN
  MAP_EVERY X_GEN_TAC[`i:num`;`x:kexpr`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `i<LENGTH(vars:kexpr list)` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(APPEND(vars:kexpr list)extra)i=SOME x` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_NTH_OPTION_APPEND_LEFT];ALL_TAC] THEN
  SUBGOAL_THEN `?ty. x=EFVar i ty /\ source_frame i ty /\ source_knownVariables(APPEND vars extra)ty`
    (X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC) THENL [ASM_MESON_TAC[SOURCE_BOUND_VARIABLES];ALL_TAC] THEN
  EXISTS_TAC `ty:kexpr` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_KNOWN_VARIABLE_PREFIX THEN
  EXISTS_TAC `extra:kexpr list` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FRAME_MONO THEN
  EXISTS_TAC `i:num` THEN ASM_MESON_TAC[LT_IMP_LE]);;
let SOURCE_VARIABLE_CONTEXT_APPEND = prove
 (`!vars extra. source_variableContext(APPEND vars extra)=
   APPEND(REVERSE(source_readFields(LENGTH vars)(MAP source_fvarTypeD extra)))(source_variableContext vars)`,
  REWRITE_TAC[SOURCE_VARIABLE_CONTEXT;MAP_APPEND;SOURCE_READ_FIELDS_APPEND;LENGTH_MAP;ADD_CLAUSES;REVERSE_APPEND]);;
let SOURCE_GSAT_CONTEXT_SUFFIX = prove
 (`!prefix Gamma S cval env phi rho. GSat S cval env(APPEND prefix Gamma)phi rho ==>
   GSat S cval env Gamma phi(shiftE(LENGTH prefix)0 rho)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[APPEND;LENGTH;SHIFTE_ZERO_FUN];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[APPEND;LENGTH;GSat] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`Gamma:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`shiftE 1 0(rho:num->V)`]) THEN
  ASM_REWRITE_TAC[SOURCE_SHIFTE_ADD_FUN]);;
let SOURCE_VARIABLE_CONTEXT_PREFIX_GSAT = prove
 (`!vars extra S cval env phi rho. GSat S cval env(source_variableContext(APPEND vars extra))phi rho ==>
   GSat S cval env(source_variableContext vars)phi(source_dropFrame(LENGTH(extra:kexpr list))rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_VARIABLE_CONTEXT_APPEND] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`REVERSE(source_readFields(LENGTH(vars:kexpr list))(MAP source_fvarTypeD extra))`;
    `source_variableContext vars`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]
    SOURCE_GSAT_CONTEXT_SUFFIX) THEN
  ASM_REWRITE_TAC[LENGTH_REVERSE;SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP;SOURCE_DROP_FRAME_SHIFT]);;
let SOURCE_RETAINED_VARIABLE_IOTA = prove
 (`!vars extra S cval env phi rho e. source_boundVariables(APPEND vars extra) /\
   source_knownVariables(APPEND vars extra)e /\ source_frame(LENGTH vars)e /\
   GSat S cval env(source_variableContext(APPEND vars extra))phi rho ==>
   source_boundVariables vars /\
   GSat S cval env(source_variableContext vars)phi(source_dropFrame(LENGTH(extra:kexpr list))rho) /\
   source_iotaGood S cval env phi(LENGTH vars)(source_variableContext vars)(source_dropFrame(LENGTH(extra:kexpr list))rho)e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_boundVariables vars /\ source_knownVariables vars e /\
    GSat S cval env(source_variableContext vars)phi(source_dropFrame(LENGTH(extra:kexpr list))rho)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BOUND_VARIABLE_PREFIX;SOURCE_KNOWN_VARIABLE_PREFIX;SOURCE_VARIABLE_CONTEXT_PREFIX_GSAT];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_IOTA_GOOD] THEN
  SUBGOAL_THEN `source_exactBindings(LENGTH vars)(source_variableContext vars)e` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_VARIABLE_EXACT_BINDINGS];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_EXACT_BINDINGS_CONTEXT;SOURCE_CTXOK;SOURCE_VARIABLE_CONTEXT_LENGTH;SOURCE_EXACT_BINDINGS_LEAVES]);;
let source_retained_variable_context_theorems=[
 "SOURCE_KNOWN_VARIABLE_PREFIX",SOURCE_KNOWN_VARIABLE_PREFIX;
 "SOURCE_BOUND_VARIABLE_PREFIX",SOURCE_BOUND_VARIABLE_PREFIX;
 "SOURCE_VARIABLE_CONTEXT_APPEND",SOURCE_VARIABLE_CONTEXT_APPEND;
 "SOURCE_GSAT_CONTEXT_SUFFIX",SOURCE_GSAT_CONTEXT_SUFFIX;
 "SOURCE_VARIABLE_CONTEXT_PREFIX_GSAT",SOURCE_VARIABLE_CONTEXT_PREFIX_GSAT;
 "SOURCE_RETAINED_VARIABLE_IOTA",SOURCE_RETAINED_VARIABLE_IOTA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RETAINED VARIABLE CONTEXT VERIFIED] %s\n%!" name)source_retained_variable_context_theorems;;
