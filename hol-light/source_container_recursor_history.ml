(* Exact primitive branches or an executed selected-record construction. *)
open Con_leche;;
open Source_container_generated_history;;
let SOURCE_CONTAINER_RECURSOR_HISTORY_STATE = new_definition
 `source_containerRecursorHistoryState S cval env <=> !c cv mi rp rules.
   Env_find env c=SOME(CIRec cv mi rp rules) ==>
   rules=[] \/ (c=natRecName /\ NatInterpretation S env cval) \/
   (c=eqRecName /\ EqInterpretation S env cval) \/
   (c=quotLiftName /\ QuotInterpretation S env cval /\ Env_find env eqName=SOME eqCI) \/
   (c=quotIndName /\ QuotInterpretation S env cval) \/
   source_containerGeneratedHistory S cval env c`;;
let SOURCE_CONTAINER_RECURSOR_HISTORY_EMPTY = prove
 (`!S cval. source_containerRecursorHistoryState S cval Env_empty`,
  REWRITE_TAC[SOURCE_CONTAINER_RECURSOR_HISTORY_STATE;ENV_EMPTY;ENV_FIND;
    env_consts;find_const;distinctness "option"]);;
let source_container_recursor_history_theorems=[
 "SOURCE_CONTAINER_RECURSOR_HISTORY_EMPTY",SOURCE_CONTAINER_RECURSOR_HISTORY_EMPTY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER HISTORY VERIFIED] %s\n%!" name)source_container_recursor_history_theorems;;
