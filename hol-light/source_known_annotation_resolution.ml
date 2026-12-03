(* Canonical known-variable bindings supply the annotations ignored by
   inference. The source parameter context already carries their support. *)
open Con_leche;;
open Source_syntax;;
open Source_canonical_annotation_support;;
open Source_variable_context;;
open Source_block_telescope;;
open Source_declaration_checks;;
let SOURCE_ANNOTATIONS_RESOLVE_FROM_LEAVES = prove
 (`!e env. (!i ty. MEM(i,ty)(source_fvarLeaves e) ==> source_constsResolve env ty) ==>
   source_annotationsResolve env e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FVARLEAVES;SOURCE_ANNOTATIONS_RESOLVE;MEM;MEM_APPEND;PAIR_EQ] THEN MESON_TAC[]);;
let SOURCE_KNOWN_ANNOTATIONS_RESOLVED = prove
 (`!e vars env. source_knownVariables vars e /\ ALL(source_constsResolve env)vars ==>
   source_annotationsResolve env e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ANNOTATIONS_RESOLVE_FROM_LEAVES THEN
  MAP_EVERY X_GEN_TAC[`i:num`;`ty:kexpr`] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`i:num`;`ty:kexpr`](REWRITE_RULE[SOURCE_KNOWN_VARIABLES](ASSUME `source_knownVariables vars e`))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN STRIP_TAC THEN
  MP_TAC(SPEC `i:num`(REWRITE_RULE[GSYM ALL_EL](ASSUME `ALL(source_constsResolve env)(vars:kexpr list)`))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE]]);;
let source_known_annotation_resolution_theorems=[
 "SOURCE_ANNOTATIONS_RESOLVE_FROM_LEAVES",SOURCE_ANNOTATIONS_RESOLVE_FROM_LEAVES;
 "SOURCE_KNOWN_ANNOTATIONS_RESOLVED",SOURCE_KNOWN_ANNOTATIONS_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE KNOWN ANNOTATION RESOLUTION VERIFIED] %s\n%!" name)source_known_annotation_resolution_theorems;;
