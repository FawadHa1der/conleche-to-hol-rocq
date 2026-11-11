(* Appending actual member holes retains all exact indexed bindings. *)
open Con_leche;;
open Source_syntax;;
open Source_variable_context;;
open Source_known_variables;;
open Source_bound_variables;;
open Source_hole_binding_scope;;
let SOURCE_BOUND_APPEND_ANNOTATIONS = prove
 (`!holes vars. source_boundVariables vars /\
   (!j x. source_nthOption holes j=SOME x ==> ?ty. x=EFVar(LENGTH vars+j)ty /\
      source_frame(LENGTH vars)ty /\ source_knownVariables vars ty) ==>
   source_boundVariables(APPEND vars holes)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[APPEND_NIL] THEN MESON_TAC[];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ty. h=EFVar(LENGTH(vars:kexpr list))ty /\ source_frame(LENGTH vars)ty /\ source_knownVariables vars ty`
   (X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC) THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`0`;`h:kexpr`]) THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_boundVariables(APPEND vars[EFVar(LENGTH(vars:kexpr list))ty])` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BOUND_VARIABLES_SNOC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `APPEND vars[EFVar(LENGTH(vars:kexpr list))ty]`) THEN
  ASM_REWRITE_TAC[GSYM APPEND_ASSOC;APPEND] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC[`j:num`;`x:kexpr`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?t. x=EFVar(LENGTH(vars:kexpr list)+SUC j)t /\ source_frame(LENGTH vars)t /\ source_knownVariables vars t`
   (X_CHOOSE_THEN `ann:kexpr` STRIP_ASSUME_TAC) THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`SUC j`;`x:kexpr`]) THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS;NOT_SUC;SUC_SUB1];ALL_TAC] THEN
  EXISTS_TAC `ann:kexpr` THEN ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_CLAUSES] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_MONO THEN EXISTS_TAC `LENGTH(vars:kexpr list)` THEN ASM_REWRITE_TAC[LE;LE_REFL];
    MATCH_MP_TAC SOURCE_KNOWN_APPEND THEN ASM_REWRITE_TAC[]]);;
let source_hole_binding_append_theorems = ["SOURCE_BOUND_APPEND_ANNOTATIONS",SOURCE_BOUND_APPEND_ANNOTATIONS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HOLE BINDING APPEND VERIFIED] %s\n%!" name)source_hole_binding_append_theorems;;
