(* Actual member-hole annotations use the existing parameter bindings. *)
open Con_leche;;
open Source_syntax;;
open Source_frame;;
open Source_constants;;
open Source_nest_syntax;;
open Source_variable_context;;
open Source_known_variables;;
open Source_bound_variables;;
open Source_replacement_known;;
open Source_crest_bindings;;
let SOURCE_FRAME_MONO = prove
 (`!d d' e. d<=d' /\ source_frame d e ==> source_frame d' e`,
  REWRITE_TAC[SOURCE_FRAME] THEN MESON_TAC[SOURCE_WSCOPED_MONO]);;
let SOURCE_BOUND_VARIABLES_FRAME = prove
 (`!vars e. source_boundVariables vars /\ MEM e vars ==> source_frame(LENGTH vars)e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_KNOWN_FRAME THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BOUND_VARIABLES;injectivity "kexpr"];
    ASM_MESON_TAC[SOURCE_BOUND_VARIABLES_SELF];
    ASM_MESON_TAC[SOURCE_BOUND_VARIABLES_MEM]]);;
let SOURCE_KNOWN_CLOSED = prove
 (`!vars e. source_fvarRange e=0 ==> source_knownVariables vars e`,
  SIMP_TAC[SOURCE_KNOWN_VARIABLES;SOURCE_ZERO_RANGE_LEAVES;MEM]);;
let SOURCE_SPECIALIZE_BINDINGS = prove
 (`!args e tail vars. ALL(\a. source_frame(LENGTH vars)a /\ source_knownVariables vars a)args /\
   source_frame(LENGTH vars)e /\ source_knownVariables vars e /\ source_instPisWith args e=SOME tail ==>
   source_frame(LENGTH vars)tail /\ source_knownVariables vars tail`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_INST_PIS_WITH;injectivity "option";ALL] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INST_PIS_WITH;distinctness "option";ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame(LENGTH(vars:kexpr list))(source_inst1 h 0 a1) /\
   source_knownVariables vars(source_inst1 h 0 a1)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS];
      MATCH_MP_TAC SOURCE_KNOWN_INSTANTIATE THEN ASM_MESON_TAC[SOURCE_KNOWN_CONSTRUCTORS]];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1 h 0 a1`;`tail:kexpr`;`vars:kexpr list`]) THEN ASM_REWRITE_TAC[]);;
let source_hole_binding_scope_theorems = [
 "SOURCE_FRAME_MONO",SOURCE_FRAME_MONO;
 "SOURCE_BOUND_VARIABLES_FRAME",SOURCE_BOUND_VARIABLES_FRAME;
 "SOURCE_KNOWN_CLOSED",SOURCE_KNOWN_CLOSED;
 "SOURCE_SPECIALIZE_BINDINGS",SOURCE_SPECIALIZE_BINDINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HOLE BINDING SCOPE VERIFIED] %s\n%!" name)source_hole_binding_scope_theorems;;
