(* The preceding accepted environment may contain earlier generated recursors.
   Its actual historical checker services are used throughout this proof. *)
(* Actual accepted constructor installation retains all old projection
   and unitlike laws and the checked declaration scope. New structure eta
   is handled separately by the concrete carrier reconstruction. *)
open Con_leche;;
open Source_container_history_services;;
open Source_block_decl_scope;;
open Source_block_shape;;
open Source_ctor_installed_model;;
open Source_ctor_installer_fresh;;
open Source_ctor_model_fold;;
open Source_container_history_accepted_operator_bounds;;
open Source_container_history_nonrecursive_formers;;
open Source_structure_invariant;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_ctor_history_install;;
open Source_ctor_structure_preserve;;
let SOURCE_CONTAINER_HISTORY_NONRECURSIVE_CONSTRUCTOR_OLD_STRUCTURE = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode allouts rootst iws first.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first ==>
   source_projectionNames(source_consBlockCtors(source_bs_nP p1)css out) /\ source_projectionScoped(source_consBlockCtors(source_bs_nP p1)css out) /\
   source_projectionTypes S(source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts)(source_consBlockCtors(source_bs_nP p1)css out) /\ source_projectionFields S(source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts)(source_consBlockCtors(source_bs_nP p1)css out) /\
   source_unitTypes S(source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts)(source_consBlockCtors(source_bs_nP p1)css out) /\ source_envScoped(source_consBlockCtors(source_bs_nP p1)css out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_containerAvailableHistoryState S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CONTAINER_HISTORY_NONRECURSIVE_FORMERS_STATE THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`source_core mode`;`pins:nat_pin_set list`;`p:source_block_shape`;`isRec:bool`;
      `hs:kexpr list`;`source_core mode`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`rootst:source_nest_state`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE_CORE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE_CORE];ALL_TAC] THEN
  MP_TAC(ASSUME `source_containerAvailableHistoryState S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out`) THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_STATE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE;SOURCE_STRUCTURE_LAWS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_envScoped(source_consBlockCtors(source_bs_nP p1)css out)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INSTALL_BLOCK_CTORS_DECL_SCOPE THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL[`source_zip(source_bs_members p1)(cvs:constant_val list)`;`source_core mode`;`out:kenv`;`out:kenv`;
      `p1:source_block_shape`;`(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`]SOURCE_BLOCK_CTORS_DECL_SCOPE) THEN
    ASM_REWRITE_TAC[FST];ALL_TAC] THEN
  SUBGOAL_THEN `source_formersFresh out(MAP FST(source_allCtors p1))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_CTOR_LIST_FRESH THEN
    MAP_EVERY EXISTS_TAC[`source_core mode`;`source_flattenEnv base`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;
      `source_core mode`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_BLOCK_CTORS_FLAT;GSYM SOURCE_BLOCK_ALL_CTORS;SOURCE_RECORDED_CTOR_READINGS;SOURCE_CTORS_PROJECTION_SCOPE] THEN
  ASM_MESON_TAC[SOURCE_CTORS_PROJECTION_LAWS;SOURCE_CTORS_UNIT_TYPES;SOURCE_BLOCK_CTORS_FLAT;SOURCE_BLOCK_ALL_CTORS]);;
let source_container_history_ctor_old_structure_theorems=["SOURCE_CONTAINER_HISTORY_NONRECURSIVE_CONSTRUCTOR_OLD_STRUCTURE",SOURCE_CONTAINER_HISTORY_NONRECURSIVE_CONSTRUCTOR_OLD_STRUCTURE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CTOR OLD STRUCTURE VERIFIED] %s\n%!" name)source_container_history_ctor_old_structure_theorems;;
