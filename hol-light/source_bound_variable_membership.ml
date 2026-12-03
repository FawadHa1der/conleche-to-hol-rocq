(* A satisfying context types the exact source binding at its actual
   reversed slot. This applies to arbitrary inherited values, including
   the nonfunctional admissible valuations used by nested induction. *)
open Con_leche;;
open Source_variable_checked_spine;;
open Source_bound_variables;;
open Source_hole_binding_scope;;
open Source_context;;
open Source_iota_fit;;
open Source_syntax;;
open Source_variable_context;;
open Source_block_telescope;;
let SOURCE_BOUND_VARIABLE_VALUE_MEMBER = prove
 (`!S cval env phi rho vars slot ty.
   source_boundVariables vars /\ source_nthOption vars slot=SOME(EFVar slot ty) /\
   GSat S cval env(source_variableContext vars)phi rho ==>
   st_mem S(rho(LENGTH vars-1-slot))(interp S cval env(source_readAt(LENGTH vars)ty)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM(EFVar slot ty)vars` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_nthOption vars slot=SOME(EFVar slot ty)`) THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(LENGTH(vars:kexpr list))(EFVar slot ty) /\ source_knownVariables vars(EFVar slot ty)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_BOUND_VARIABLES_FRAME;MATCH_MP_TAC SOURCE_BOUND_VARIABLES_SELF] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
   `vars:kexpr list`;`EFVar slot ty`]SOURCE_VARIABLE_BOUND_IOTA) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[SOURCE_IOTA_GOOD] THEN STRIP_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`LENGTH(vars:kexpr list)`;
   `source_variableContext vars`;`EFVar slot ty`;`slot:num`;`ty:kexpr`;`rho:num->V`]SOURCE_LEAF_MEMBER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REWRITE_TAC[SOURCE_FVARLEAVES;MEM];MESON_TAC[]]);;
let source_bound_variable_membership_theorems=["SOURCE_BOUND_VARIABLE_VALUE_MEMBER",SOURCE_BOUND_VARIABLE_VALUE_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BOUND VARIABLE MEMBERSHIP VERIFIED] %s\n%!" name)source_bound_variable_membership_theorems;;
