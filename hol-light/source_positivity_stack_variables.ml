(* The enclosing stack is a concrete list of source variables. Successful
   group checks identify its new annotations with the walk's actual holes. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_group_instances;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_stack_indices;;
open Source_container_hole_frames;;
let SOURCE_POS_STACK_VARIABLES = new_definition
 `source_posStackVariables ctx prog base = APPEND base
   (source_mapIdx(\j h. EFVar(source_hiAt ctx 0+j)(source_posHoleType ctx h))(REVERSE prog))`;;
let SOURCE_POS_STACK_VARIABLES_NIL = prove
 (`!ctx base. source_posStackVariables ctx[]base=base`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_STACK_VARIABLES;REVERSE] THEN
  SUBGOAL_THEN `source_mapIdx(\j h. EFVar(source_hiAt ctx 0+j)(source_posHoleType ctx h))[]=[]` SUBST1_TAC THENL
   [MESON_TAC[SOURCE_MAP_IDX_LENGTH;LENGTH;LENGTH_EQ_NIL];REWRITE_TAC[APPEND_NIL]]);;
let SOURCE_POS_STACK_VARIABLES_LENGTH = prove
 (`!ctx prog base. LENGTH base=source_hiAt ctx 0 ==>
   LENGTH(source_posStackVariables ctx prog base)=source_hiAt ctx(LENGTH prog)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_POS_STACK_VARIABLES;LENGTH_APPEND;SOURCE_MAP_IDX_LENGTH;LENGTH_REVERSE;
   SOURCE_HI_AT;ADD_CLAUSES;ADD_ASSOC]);;
let SOURCE_POS_STACK_VARIABLES_GROUP = prove
 (`!ctx prog base us ds grp.
   source_posGroupInstances ctx prog us ds grp ==>
   source_posStackVariables ctx(source_posGroupStack ctx prog us ds grp)base=
   APPEND(source_posStackVariables ctx prog base)
    (source_mapIdx(\j p. EFVar(source_hiAt ctx(LENGTH prog)+j)(SND p))grp)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_POS_STACK_VARIABLES;SOURCE_POS_GROUP_STACK;REVERSE_APPEND;REVERSE_REVERSE;
   SOURCE_POS_MAP_IDX_APPEND;LENGTH_REVERSE;SOURCE_POS_MAP_IDX_MAP;APPEND_ASSOC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[LIST_EQ;SOURCE_MAP_IDX_LENGTH] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[SOURCE_POS_MAP_IDX_EL] THEN
  SUBGOAL_THEN
   `source_posHoleType ctx(SourceNestHole(SourceNestKey(FST(EL j(grp:(kname#kexpr)list)))us ds)
     (source_hiAt ctx(LENGTH(prog:source_nest_hole list))))=SND(EL j grp)` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_GROUP_CHECKED_HOLE_TYPE THEN EXISTS_TAC `prog:source_nest_hole list` THEN
    EXISTS_TAC `grp:(kname#kexpr)list` THEN ASM_SIMP_TAC[MEM_EL];
    REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES;ADD_ASSOC]]);;
let source_positivity_stack_variables_theorems=[
 "SOURCE_POS_STACK_VARIABLES_NIL",SOURCE_POS_STACK_VARIABLES_NIL;
 "SOURCE_POS_STACK_VARIABLES_LENGTH",SOURCE_POS_STACK_VARIABLES_LENGTH;
 "SOURCE_POS_STACK_VARIABLES_GROUP",SOURCE_POS_STACK_VARIABLES_GROUP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY STACK VARIABLES VERIFIED] %s\n%!" name)source_positivity_stack_variables_theorems;;
