(* The source cache-reset branch inherits its actual root holes by dropping
   the ancestor prefix. No replacement by an arbitrary true valuation occurs. *)
open Con_leche;;
open Source_nest_records;;
open Source_positivity_admissible_values;;
open Source_syntax;;
open Source_positivity_reset_frames;;
open Source_positivity_ambient_values;;
open Source_positivity_stack_variables;;
open Source_positivity_hole_cases;;
open Source_recursive_root_occurrences;;
open Source_retained_variable_context;;
open Source_recursive_frame_shift;;
open Source_container_hole_frames;;
let SOURCE_POS_AMBIENT_RESET_ADMISSIBLE = prove
 (`!S cval env phi rootPhi ctx base blocks current rows initial dt target b child prog G sigma.
   source_posAncestor rows b=prog /\ source_posAncestor rows child=[] /\
   source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows initial dt target b G sigma ==>
   source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows initial dt target child G
    (source_dropFrame(LENGTH prog)sigma)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[SOURCE_POS_AMBIENT_ADMISSIBLE_VALUES;ASSUME `source_posAncestor rows b=prog`]
   (ASSUME `source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows initial dt target b G sigma`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(LABEL_TAC "root_holes"))) THEN
  REWRITE_TAC[SOURCE_POS_AMBIENT_ADMISSIBLE_VALUES;ASSUME `source_posAncestor rows child=[]`;
   SOURCE_POS_STACK_VARIABLES_NIL;LENGTH] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL[`base:kexpr list`;
     `source_mapIdx(\j h. EFVar(source_hiAt ctx 0+j)(source_posHoleType ctx h))(REVERSE(prog:source_nest_hole list))`;
     `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`sigma:num->V`]
      SOURCE_VARIABLE_CONTEXT_PREFIX_GSAT) THEN
    ASM_REWRITE_TAC[SOURCE_MAP_IDX_LENGTH;LENGTH_REVERSE;GSYM SOURCE_POS_STACK_VARIABLES];
    MP_TAC(ISPECL[`source_ctxNumParams ctx`;`source_hiAt ctx 0`;`LENGTH(prog:source_nest_hole list)`;
      `sigma:num->V`;`source_posReadback S cval env phi ctx prog dt target`]SOURCE_CLOSED_HOLES_DROP_AGREE) THEN
    REWRITE_TAC[SOURCE_POS_READBACK_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[SOURCE_HI_AT;GSYM ADD_ASSOC;LE_ADD];
      MP_TAC(ASSUME `source_agreeOff(source_closedHoles(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))(source_ctxNumParams ctx)
        (source_hiAt ctx(LENGTH prog)))sigma(source_posReadback S cval env phi ctx prog dt target)`) THEN
      REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES;ADD_ASSOC]];
    MAP_EVERY X_GEN_TAC[`slot:num`;`h:source_nest_hole`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `slot<source_hiAt ctx 0` ASSUME_TAC THENL
     [MP_TAC(ISPECL[`ctx:source_nest_ctx`;`[]:source_nest_hole list`;`slot:num`;`h:source_nest_hole`]SOURCE_NEST_HOLE_CASES) THEN
      ASM_REWRITE_TAC[LENGTH;LT] THEN MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `source_nestHoleAt ctx prog slot=SOME h` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SOURCE_NEST_ROOT_LOOKUP];ALL_TAC] THEN
    REMOVE_THEN "root_holes"(MP_TAC o SPECL[`slot:num`;`h:source_nest_hole`]) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_POS_OWNER_AT;SOURCE_DROP_FRAME] THEN
    SUBGOAL_THEN `source_hiAt ctx(LENGTH(prog:source_nest_hole list))-1-slot=
     (source_hiAt ctx 0-1-slot)+LENGTH prog` SUBST1_TAC THENL
     [SUBGOAL_THEN `source_hiAt ctx(LENGTH(prog:source_nest_hole list))=source_hiAt ctx 0+LENGTH prog` SUBST1_TAC THENL
       [REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES;ADD_ASSOC];ASM_SIMP_TAC[SOURCE_OFFSET_ADD]];
      REWRITE_TAC[]]]);;
let source_positivity_ambient_reset_admissible_theorems=["SOURCE_POS_AMBIENT_RESET_ADMISSIBLE",SOURCE_POS_AMBIENT_RESET_ADMISSIBLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT RESET ADMISSIBLE VERIFIED] %s\n%!" name)source_positivity_ambient_reset_admissible_theorems;;
