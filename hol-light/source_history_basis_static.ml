(* Actual basis installation preserves the static checker invariants and
   every metadata guard, including inherited eta constructions. *)
open Con_leche;;
open Source_basis_scope;;

open Source_value_scope;;
open Source_block_iota_scopes;;

open Source_history_static_state;;
open Source_basis_model;;
open Source_basis_native;;
open Source_basis_reduce;;
open Source_structure_invariant;;
open Source_nat_availability;;
open Source_eta_build_basis;;
open Source_runtime_iota_shape;;
open Source_basis_iota_scope;;
open Source_k_capability_install;;
open Source_sort_capability_install;;
open Source_resolution_eta_values;;
let SOURCE_HISTORY_STATIC_BASIS = prove
 (`!kind S cval env out. SetTheory S /\ source_historyStaticState S cval env /\ source_checkBasis env kind=INR out ==>
   source_historyStaticState S(source_basisReading kind S cval)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_HISTORY_STATIC_STATE] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BASIS_GRADED];
    ASM_MESON_TAC[SOURCE_BASIS_SCOPE];
    ASM_MESON_TAC[SOURCE_BASIS_PRESERVES_NATIVE];
    ASM_MESON_TAC[SOURCE_BASIS_PRESERVES_NATIVE];
    ASM_MESON_TAC[SOURCE_BASIS_PRESERVES_REDUCE];
    ASM_MESON_TAC[SOURCE_STRUCTURE_LAWS_BASIS];
    ASM_MESON_TAC[SOURCE_NAT_GUARDED_BASIS];
    ASM_MESON_TAC[SOURCE_ETA_BUILD_VALUES_BASIS]]);;
let SOURCE_RUNTIME_IOTA_SHAPE_BASIS = prove
 (`!kind env out. source_runtimeIotaShape env /\ source_checkBasis env kind=INR out ==>
   source_runtimeIotaShape out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RUNTIME_IOTA_SHAPE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_iotaScoped out` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BASIS_IOTA_SCOPE THEN MAP_EVERY EXISTS_TAC[`env:kenv`;`kind:basis_kind`] THEN
    ASM_REWRITE_TAC[SOURCE_IOTA_SCOPED];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_IOTA_SCOPED];ASM_MESON_TAC[SOURCE_IOTA_SCOPED];
    ASM_MESON_TAC[SOURCE_K_SHAPE_BASIS];ASM_MESON_TAC[SOURCE_SORT_GUARD_BASIS];
    ASM_MESON_TAC[SOURCE_BASIS_STORED_ETA]]);;
let source_history_basis_static_theorems=["SOURCE_HISTORY_STATIC_BASIS",SOURCE_HISTORY_STATIC_BASIS;
"SOURCE_RUNTIME_IOTA_SHAPE_BASIS",SOURCE_RUNTIME_IOTA_SHAPE_BASIS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE HISTORY BASIS VERIFIED] %s\n%!" name)source_history_basis_static_theorems;;
