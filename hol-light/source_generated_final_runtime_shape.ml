(* Actual successful pass and generator checks establish every runtime
   metadata guard for the complete final recursor store. *)
open Con_leche;;
open Source_runtime_iota_shape;;
open Source_block_iota_scopes;;
open Source_rule_scope_install;;
open Source_rule_rhs_install;;
open Source_k_capability_state;;
open Source_sort_capability_state;;
open Source_resolution_eta_store;;
let SOURCE_GENERATED_FINAL_RUNTIME_SHAPE = prove
 (`!r fe p isRec q env nested block rows.
   source_runtimeIotaShape env /\ source_checkBlockPass r fe p isRec=INR q /\
   source_genRecCheck r env(source_passShape q)nested(source_passParams q)(source_passTable q)
    (source_passReading q)(source_passClasses q)(source_passFormers q)block=INR rows ==>
   source_runtimeIotaShape(source_consBlockRecsT(Env_find env)(source_passShape q)0 rows env)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RUNTIME_IOTA_SHAPE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_majorParamScope(source_bs_nP(source_passShape q)))(source_passClasses q)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_PASS_CLASS_SCOPE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`source_passShape q`;`nested:bool`;`source_passParams q`;
     `source_passTable q`;`source_passReading q`;`source_passClasses q`;`source_passFormers q`;`block:constant_info list`;
     `rows:(constant_val#source_target_major#kexpr list)list`;`Env_find env`;`env:kenv`]SOURCE_GEN_REC_RULES_SCOPE) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`source_passShape q`;`nested:bool`;`source_passParams q`;
     `source_passTable q`;`source_passReading q`;`source_passClasses q`;`source_passFormers q`;`block:constant_info list`;
     `rows:(constant_val#source_target_major#kexpr list)list`;`Env_find env`;`0`;`env:kenv`]SOURCE_GEN_REC_INSTALLED_RHS_SCOPE) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_K_SHAPE_INSTALL_RECS THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SOURCE_SORT_GUARD_INSTALL_RECS THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`source_passShape q`;`nested:bool`;`source_passParams q`;
     `source_passTable q`;`source_passReading q`;`source_passClasses q`;`source_passFormers q`;`block:constant_info list`;
     `rows:(constant_val#source_target_major#kexpr list)list`;`0`]SOURCE_GEN_REC_STORED_ETA) THEN ASM_REWRITE_TAC[]]);;
let source_generated_final_runtime_shape_theorems=["SOURCE_GENERATED_FINAL_RUNTIME_SHAPE",SOURCE_GENERATED_FINAL_RUNTIME_SHAPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED FINAL RUNTIME SHAPE VERIFIED] %s\n%!" name)source_generated_final_runtime_shape_theorems;;
