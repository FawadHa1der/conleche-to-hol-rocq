(* Syntactic provenance of annotated variables. Every leaf is tied to the
   exact source binding occupying its index. *)
open Con_leche;;
open Source_syntax;;
open Source_block_telescope;;
open Source_variable_context;;
let SOURCE_KNOWN_SUB = prove
 (`!vars e out. source_leavesSub out e /\ source_knownVariables vars e ==> source_knownVariables vars out`,
  REWRITE_TAC[SOURCE_LEAVES_SUB;SOURCE_KNOWN_VARIABLES] THEN MESON_TAC[]);;
let SOURCE_KNOWN_APP = prove
 (`!vars a b. source_knownVariables vars(EApp a b) <=> source_knownVariables vars a /\ source_knownVariables vars b`,
  REWRITE_TAC[SOURCE_KNOWN_VARIABLES;SOURCE_FVARLEAVES;MEM_APPEND] THEN MESON_TAC[]);;
let SOURCE_KNOWN_FVAR = prove
 (`!vars i ty. source_nthOption vars i=SOME(EFVar i ty) /\ source_knownVariables vars ty ==>
   source_knownVariables vars(EFVar i ty)`,
  REWRITE_TAC[SOURCE_KNOWN_VARIABLES;SOURCE_FVARLEAVES;MEM;PAIR_EQ] THEN MESON_TAC[]);;
let SOURCE_NTH_OPTION_APPEND_LEFT = prove
 (`!xs:A list. !ys i. i<LENGTH xs ==> source_nthOption(APPEND xs ys)i=source_nthOption xs i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `i<LENGTH(xs:A list)+LENGTH(ys:A list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LTE_TRANS;LE_ADD];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH_APPEND;EL_APPEND]);;
let SOURCE_KNOWN_APPEND = prove
 (`!vars extra e. source_knownVariables vars e ==> source_knownVariables(APPEND vars extra)e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_KNOWN_VARIABLES] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC[`i:num`;`ty:kexpr`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_nthOption(vars:kexpr list)i=SOME(EFVar i ty)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `i<LENGTH(vars:kexpr list)` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_NTH_OPTION_APPEND_LEFT]);;
let SOURCE_KNOWN_INSTANTIATE = prove
 (`!vars e v k. source_knownVariables vars e /\ source_knownVariables vars v ==>
   source_knownVariables vars(source_inst1 v k e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_KNOWN_VARIABLES] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC[`i:num`;`ty:kexpr`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL[`e:kexpr`;`v:kexpr`;`k:num`;`(i:num,ty:kexpr)`] SOURCE_INSTANTIATE_LEAVES) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_SCOPE_FROM_LEAVES = prove
 (`!e d. (!i ty. MEM(i,ty)(source_fvarLeaves e) ==> i<d /\ source_wscoped i ty) ==> source_wscoped d e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_WSCOPED;SOURCE_FVARLEAVES;MEM;MEM_APPEND;PAIR_EQ] THEN MESON_TAC[]);;
let SOURCE_KNOWN_SCOPE = prove
 (`!vars e. (!i ty. source_nthOption vars i=SOME(EFVar i ty) ==> source_wscoped i ty) /\
   source_knownVariables vars e ==> source_wscoped(LENGTH vars)e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_KNOWN_VARIABLES] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_SCOPE_FROM_LEAVES THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN]);;
let SOURCE_KNOWN_FRAME = prove
 (`!vars e. (!i ty. source_nthOption vars i=SOME(EFVar i ty) ==> source_frame i ty) /\
   source_knownVariables vars e /\ source_bvarBound e=0 ==> source_frame(LENGTH vars)e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FRAME] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_KNOWN_SCOPE THEN ASM_MESON_TAC[SOURCE_FRAME];
    REWRITE_TAC[SOURCE_LEAVES_BOUNDED] THEN ASM_MESON_TAC[SOURCE_KNOWN_VARIABLES;SOURCE_FRAME]]);;
let source_known_variables_theorems = [
 "SOURCE_KNOWN_SUB",SOURCE_KNOWN_SUB;
 "SOURCE_KNOWN_APP",SOURCE_KNOWN_APP;
 "SOURCE_KNOWN_FVAR",SOURCE_KNOWN_FVAR;
 "SOURCE_NTH_OPTION_APPEND_LEFT",SOURCE_NTH_OPTION_APPEND_LEFT;
 "SOURCE_KNOWN_APPEND",SOURCE_KNOWN_APPEND;
 "SOURCE_KNOWN_INSTANTIATE",SOURCE_KNOWN_INSTANTIATE;
 "SOURCE_SCOPE_FROM_LEAVES",SOURCE_SCOPE_FROM_LEAVES;
 "SOURCE_KNOWN_SCOPE",SOURCE_KNOWN_SCOPE;
 "SOURCE_KNOWN_FRAME",SOURCE_KNOWN_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE KNOWN VARIABLES VERIFIED] %s\n%!" name)source_known_variables_theorems;;
