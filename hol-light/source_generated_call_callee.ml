(* The generated call's first-recursion lookup keeps its requested source
   class whenever the actual class reader contains that class. *)
open Con_leche;;
open Source_generated_call_data;;
let SOURCE_CALL_RECURSOR_FOUND = prove
 (`!rd t. MEM t(source_readClasses rd) ==>
   ?r. source_find(\r. source_getDefault(source_readClasses rd)r 0=t)
    (list_of_seq(\i. i)(LENGTH(source_readClasses rd)))=SOME r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM_EXISTS_EL] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC SOURCE_FIND_EXISTS THEN EXISTS_TAC `i:num` THEN
  ASM_REWRITE_TAC[SOURCE_GET_DEFAULT;SOURCE_SEQ_MEMBER] THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]);;
let SOURCE_CALL_RECURSOR_CLASS = prove
 (`!rd t. MEM t(source_readClasses rd) ==>
   source_callRecursor rd t<LENGTH(source_readClasses rd) /\ source_callClass rd(source_callRecursor rd t)=t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`rd:source_class_read`;`t:num`]SOURCE_CALL_RECURSOR_FOUND) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` ASSUME_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_CALL_RECURSOR;SOURCE_CALL_CLASS] THEN
  MP_TAC(ISPECL[`list_of_seq(\i:num. i)(LENGTH(source_readClasses rd))`;
    `\r. source_getDefault(source_readClasses rd)r 0=t`;`r:num`]SOURCE_FIND_SOME) THEN
  ASM_REWRITE_TAC[SOURCE_SEQ_MEMBER] THEN MESON_TAC[]);;
let source_generated_call_callee_theorems=[
 "SOURCE_CALL_RECURSOR_FOUND",SOURCE_CALL_RECURSOR_FOUND;
 "SOURCE_CALL_RECURSOR_CLASS",SOURCE_CALL_RECURSOR_CLASS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED CALL CALLEE VERIFIED] %s\n%!" name)source_generated_call_callee_theorems;;
