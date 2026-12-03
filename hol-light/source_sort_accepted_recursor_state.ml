(* Accepted declaration history carries the exact non-propositional
   guard invariant through this block and its recursor installation. *)
open Con_leche;;
open Source_sort_capability_state;;
open Source_sort_capability_install;;
open Source_sort_capability_fold;;
let SOURCE_SORT_ACCEPTED_RECURSOR_STATE = prove
 (`!hcalls hpins history fe calls p isRec q np env find rows.
   source_checkFullFold hcalls hpins source_fullEmpty history=INR fe /\
   source_checkBlockPass calls fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) ==>
   source_sortGuardState(source_consBlockRecsT find(source_passShape q)0 rows env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_SORT_GUARD_INSTALL_RECS THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_SORT_GUARD_INSTALL_CTORS THEN
  MATCH_MP_TAC(SPECL[`calls:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]SOURCE_SORT_GUARD_BLOCK_PASS) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN MATCH_MP_TAC SOURCE_SORT_ACCEPTED_FOLD_CAPABILITY THEN
  MAP_EVERY EXISTS_TAC[`history:kdeclaration list`;`hcalls:source_calls`;`hpins:nat_pin_set list`] THEN FIRST_ASSUM ACCEPT_TAC);;
let source_sort_accepted_recursor_state_theorems=["SOURCE_SORT_ACCEPTED_RECURSOR_STATE",SOURCE_SORT_ACCEPTED_RECURSOR_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SORT ACCEPTED RECURSOR STATE VERIFIED] %s\n%!" name)source_sort_accepted_recursor_state_theorems;;
