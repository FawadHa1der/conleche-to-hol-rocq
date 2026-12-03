(* Successful actual former checking preserves every runtime metadata
   guard even before the constructors and new recursors are installed. *)
open Con_leche;;
open Source_runtime_iota_shape;;
open Source_block_iota_scopes;;
open Source_k_capability_state;;
open Source_sort_capability_install;;
open Source_resolution_eta_store;;
open Source_block_formers;;
let SOURCE_CHECKED_FORMERS_RUNTIME_SHAPE = prove
 (`!r env p isRec out cvs p1. source_runtimeIotaShape env /\ source_nameNodup(source_memberNames p) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==> source_runtimeIotaShape out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_RUNTIME_IOTA_SHAPE](ASSUME `source_runtimeIotaShape env`)) THEN
  SUBGOAL_THEN `out=source_consBlockInds p1 isRec cvs 0 env` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_iotaScoped out` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`]
     SOURCE_BLOCK_INDS_IOTA_SCOPE) THEN ASM_REWRITE_TAC[SOURCE_IOTA_SCOPED];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_RUNTIME_IOTA_SHAPE] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_IOTA_SCOPED];ASM_MESON_TAC[SOURCE_IOTA_SCOPED];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_K_SHAPE_INSTALL_INDS THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`]
     SOURCE_SORT_GUARD_CHECKED_INDS) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`]
     SOURCE_ACCEPTED_FORMERS_STORED_ETA) THEN ASM_REWRITE_TAC[]]);;
let source_former_runtime_shape_theorems=["SOURCE_CHECKED_FORMERS_RUNTIME_SHAPE",SOURCE_CHECKED_FORMERS_RUNTIME_SHAPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FORMER RUNTIME SHAPE VERIFIED] %s\n%!" name)source_former_runtime_shape_theorems;;
