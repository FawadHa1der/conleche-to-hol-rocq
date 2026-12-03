(* Successful former checking resolves each actual signature before and
   after its installation. This supplies the context-support proof from
   executed source checks, without a premise about arbitrary arguments. *)
open Con_leche;;
open Source_resolution_block_store;;
open Source_resolution_install;;
open Source_resolution_stored;;
open Source_resolution_constructor_store;;
open Source_block_pass;;
open Source_block_retention;;
let SOURCE_BLOCK_PASS_FORMER_RESOLVED = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   ALL(\cv. source_constsResolve(source_flattenEnv(source_passEnv q))(cv_type cv))(source_passFormers q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
   SOURCE_BLOCK_PASS_FORMERS) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `env1:kenv` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ALL(\cv. source_constsResolve(source_flattenEnv fe)(cv_type cv))(source_passFormers q)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_FORMER_TYPES_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`env1:kenv`;`source_passShape q`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_namesGrow(source_flattenEnv fe)(source_flattenEnv(source_passEnv q))` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_NAMES_GROW_PRESENT] THEN MATCH_MP_TAC SOURCE_BLOCK_PASS_PRESENT THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  UNDISCH_TAC `ALL(\cv. source_constsResolve(source_flattenEnv fe)(cv_type cv))(source_passFormers q)` THEN
  MATCH_MP_TAC MONO_ALL THEN X_GEN_TAC `cv:constant_val` THEN BETA_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_RESOLVE_NAMES_GROW THEN EXISTS_TAC `source_flattenEnv fe` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_pass_former_resolution_theorems=["SOURCE_BLOCK_PASS_FORMER_RESOLVED",SOURCE_BLOCK_PASS_FORMER_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PASS FORMER RESOLUTION VERIFIED] %s\n%!" name)source_pass_former_resolution_theorems;;
