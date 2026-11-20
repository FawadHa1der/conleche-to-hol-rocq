(* Empty valuation relations give vacuous field support. A nonempty
   relation recovers the actual global frame from the source typing witness. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_universe;;
open Source_nested_variable_types;;
open Source_variable_type_context;;
open Source_nested_field_leaves;;
open Source_nested_bound_invariant;;
open Source_recursive_fields;;
open Source_checked_prefix_frames;;
let SOURCE_NESTED_EMPTY_CONCLUSION = prove
 (`!S cval env phi ctx w prog d nf q rel.
   SetTheory S /\ ~(?rho rho'. rel rho rho') ==>
   source_nestedFieldConclusion S cval env phi ctx w prog d nf q rel`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_NESTED_FIELD_CONCLUSION] THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_FIELD_PT] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  EXISTS_TAC `\rho:num->V. st_empty S` THEN REWRITE_TAC[SOURCE_NESTED_BOUND_INVARIANT_CONST] THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_FIELD_ACC] THEN ASM_MESON_TAC[];
    REWRITE_TAC[SOURCE_SMALL_AT] THEN ASM_SIMP_TAC[ST_EMPTY_CORE;st_mem;st_tg;C_EMPTY_MEM_TG;GSYM SET_THEORY]]);;
let SOURCE_NESTED_NONEMPTY_FRAME = prove
 (`!S cval env phi rel d e. source_nestedVariableTypes S cval env phi rel d e /\
   (?rho rho'. rel rho rho') ==> source_frame d e`,
  REWRITE_TAC[SOURCE_NESTED_VARIABLE_TYPES;SOURCE_VARIABLE_TYPE_AT] THEN MESON_TAC[]);;
let SOURCE_NESTED_KEY_ARGUMENT_FRAMES = prove
 (`!S cval env phi rel d n us ds indices hi.
   source_nestedVariableTypes S cval env phi rel d(mkAppN(EConst n us)(APPEND ds indices)) /\
   (?rho rho'. rel rho rho') /\ ALL(\a. source_fvarRange a<=hi)ds ==>
   ALL(source_frame hi)ds`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_frame d)(ds:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NESTED_NONEMPTY_FRAME;SOURCE_FRAME_MKAPPN;ALL_APPEND];ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_FRAME] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_FRAME;SOURCE_WSCOPED_RANGE_TIGHTEN]);;
let source_nested_empty_relation_theorems=[
 "SOURCE_NESTED_EMPTY_CONCLUSION",SOURCE_NESTED_EMPTY_CONCLUSION;
 "SOURCE_NESTED_NONEMPTY_FRAME",SOURCE_NESTED_NONEMPTY_FRAME;
 "SOURCE_NESTED_KEY_ARGUMENT_FRAMES",SOURCE_NESTED_KEY_ARGUMENT_FRAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED EMPTY RELATION VERIFIED] %s\n%!" name)source_nested_empty_relation_theorems;;
