(* Constructor insertion preserves every concrete iota metadata guard. *)
open Con_leche;;
open Source_runtime_iota_shape;;
open Source_block_iota_scopes;;
open Source_k_capability_state;;
open Source_sort_capability_state;;
open Source_resolution_eta_store;;
let SOURCE_CTORS_RUNTIME_SHAPE = prove
 (`!r env0 env p members css sorts np. source_runtimeIotaShape env /\
   source_checkBlockCtors r env0 env p members=INR(css,sorts) ==>
   source_runtimeIotaShape(source_consBlockCtors np css env)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RUNTIME_IOTA_SHAPE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_iotaScoped(source_consBlockCtors np css env)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_CTORS_IOTA_SCOPE THEN ASM_REWRITE_TAC[SOURCE_IOTA_SCOPED];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_IOTA_SCOPED];ASM_MESON_TAC[SOURCE_IOTA_SCOPED];
    MATCH_MP_TAC SOURCE_K_SHAPE_INSTALL_CTORS THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SOURCE_SORT_GUARD_INSTALL_CTORS THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL[`r:source_calls`;`env0:kenv`;`env:kenv`;`p:source_block_shape`;
      `members:(source_member_shape#constant_val)list`;`(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`;`np:num`]
      SOURCE_ACCEPTED_CTORS_STORED_ETA) THEN ASM_REWRITE_TAC[FST]]);;
let source_ctor_runtime_shape_theorems=["SOURCE_CTORS_RUNTIME_SHAPE",SOURCE_CTORS_RUNTIME_SHAPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[HISTORY CTOR RUNTIME VERIFIED] %s\n%!" name)source_ctor_runtime_shape_theorems;;
