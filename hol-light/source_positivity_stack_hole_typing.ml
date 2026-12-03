(* The actual indexed ancestor stack determines each inherited binding's
   exact instantiated annotation. Its GSat valuation supplies the value's
   type even when that value is arbitrary under the induction predicate. *)
open Con_leche;;
open Source_bound_variable_membership;;
open Source_positivity_stack_variables;;
open Source_positivity_group_instances;;
open Source_recursive_group_occurrences;;
open Source_group_image_frame;;
let SOURCE_POS_STACK_HOLE_BINDING = prove
 (`!ctx prog base i h. LENGTH base=source_hiAt ctx 0 /\
   source_nthOption(REVERSE prog)i=SOME h ==>
   source_nthOption(source_posStackVariables ctx prog base)(source_hiAt ctx 0+i)=
    SOME(EFVar(source_hiAt ctx 0+i)(source_posHoleType ctx h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(source_hiAt ctx 0+i<source_hiAt ctx 0)` ASSUME_TAC THENL
   [REWRITE_TAC[NOT_LT;LE_ADD];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_POS_STACK_VARIABLES;SOURCE_NTH_APPEND_SPLIT;ASSUME `LENGTH(base:kexpr list)=source_hiAt ctx 0`;
   ASSUME `~(source_hiAt ctx 0+i<source_hiAt ctx 0)`;ADD_SUB2] THEN
  MP_TAC(ISPECL[`\j h. EFVar(source_hiAt ctx 0+j)(source_posHoleType ctx h)`;
   `REVERSE(prog:source_nest_hole list)`;`i:num`;`h:source_nest_hole`]SOURCE_MAP_IDX_NTH) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let SOURCE_POS_STACK_HOLE_MEMBER = prove
 (`!S cval env phi ctx prog base sigma i h.
   LENGTH base=source_hiAt ctx 0 /\ source_nthOption(REVERSE prog)i=SOME h /\
   source_boundVariables(source_posStackVariables ctx prog base) /\
   GSat S cval env(source_variableContext(source_posStackVariables ctx prog base))phi sigma ==>
   st_mem S(sigma(source_hiAt ctx(LENGTH prog)-1-(source_hiAt ctx 0+i)))
    (interp S cval env(source_readAt(source_hiAt ctx(LENGTH prog))(source_posHoleType ctx h))phi sigma)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`base:kexpr list`;`i:num`;`h:source_nest_hole`]
   SOURCE_POS_STACK_HOLE_BINDING) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`sigma:num->V`;
   `source_posStackVariables ctx prog base`;`source_hiAt ctx 0+i`;`source_posHoleType ctx h`]
   SOURCE_BOUND_VARIABLE_VALUE_MEMBER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   SIMP_TAC[SOURCE_POS_STACK_VARIABLES_LENGTH;ASSUME `LENGTH(base:kexpr list)=source_hiAt ctx 0`]]);;
let source_positivity_stack_hole_typing_theorems=[
 "SOURCE_POS_STACK_HOLE_BINDING",SOURCE_POS_STACK_HOLE_BINDING;
 "SOURCE_POS_STACK_HOLE_MEMBER",SOURCE_POS_STACK_HOLE_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY STACK HOLE TYPING VERIFIED] %s\n%!" name)source_positivity_stack_hole_typing_theorems;;
