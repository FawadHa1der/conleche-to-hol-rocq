(* Closing the actual enclosing variables gives precisely the old context
   followed by the current group's checked former annotations. *)
open Con_leche;;
open Source_positivity_stack_variables;;
open Source_retained_variable_context;;
open Source_stored_group_context;;
let SOURCE_POS_STACK_CONTEXT = new_definition
 `source_posStackContext ctx prog base=source_variableContext(source_posStackVariables ctx prog base)`;;
let SOURCE_POS_STACK_CONTEXT_NIL = prove
 (`!ctx base. source_posStackContext ctx[]base=source_variableContext base`,
  REWRITE_TAC[SOURCE_POS_STACK_CONTEXT;SOURCE_POS_STACK_VARIABLES_NIL]);;
let SOURCE_POS_STACK_CONTEXT_LENGTH = prove
 (`!ctx prog base. LENGTH base=source_hiAt ctx 0 ==>
   LENGTH(source_posStackContext ctx prog base)=source_hiAt ctx(LENGTH prog)`,
  SIMP_TAC[SOURCE_POS_STACK_CONTEXT;SOURCE_VARIABLE_CONTEXT_LENGTH;SOURCE_POS_STACK_VARIABLES_LENGTH]);;
let SOURCE_POS_STACK_CONTEXT_GROUP = prove
 (`!ctx prog base us ds grp.
   LENGTH base=source_hiAt ctx 0 /\ source_posGroupInstances ctx prog us ds grp ==>
   source_posStackContext ctx(source_posGroupStack ctx prog us ds grp)base=
   APPEND(REVERSE(source_readFields(source_hiAt ctx(LENGTH prog))(MAP SND grp)))
    (source_posStackContext ctx prog base)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_POS_STACK_CONTEXT;SOURCE_POS_STACK_VARIABLES_GROUP;SOURCE_VARIABLE_CONTEXT_APPEND;
   SOURCE_POS_STACK_VARIABLES_LENGTH;SOURCE_GROUP_HOLE_TYPES]);;
let source_positivity_stack_context_theorems=[
 "SOURCE_POS_STACK_CONTEXT_NIL",SOURCE_POS_STACK_CONTEXT_NIL;
 "SOURCE_POS_STACK_CONTEXT_LENGTH",SOURCE_POS_STACK_CONTEXT_LENGTH;
 "SOURCE_POS_STACK_CONTEXT_GROUP",SOURCE_POS_STACK_CONTEXT_GROUP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY STACK CONTEXT VERIFIED] %s\n%!" name)source_positivity_stack_context_theorems;;
