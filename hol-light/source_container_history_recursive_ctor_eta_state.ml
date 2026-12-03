(* The preceding accepted environment may contain earlier generated recursors.
   Its actual historical checker services are used throughout this proof. *)
(* Recursive blocks cannot enable new eta heads; nonrecursive heads use
   the checked reconstruction, while earlier heads retain their values. *)
open Con_leche;;
open Source_container_history_services;;
open Source_basis_native;;
open Source_block_formers;;
open Source_ctor_eta_origins;;
open Source_ctor_installer_fresh;;
open Source_ctor_native_install;;
open Source_ctor_prior_heads;;
open Source_eta_family;;
open Source_eta_names_fold;;
open Source_former_results;;
open Source_container_history_ctor_eta_family;;
open Source_resolution_lookup_growth;;
open Source_structure_invariant;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_ctor_history_install;;
open Source_container_history_ctor_eta_state;;
open Source_ctor_eta_shape;;
let SOURCE_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTOR_ETA = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode allouts rootst iws first reading installed.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first /\
   reading=source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts /\ installed=source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out ==> source_etaValues S reading installed`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_formersFresh out(MAP FST(source_allCtors p1))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_CTOR_LIST_FRESH THEN
    MAP_EVERY EXISTS_TAC[`source_core mode`;`source_flattenEnv base`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;
      `source_core mode`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_lookupGrowth(source_flattenEnv base)installed` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_TRANS THEN EXISTS_TAC `out:kenv` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_LOOKUP_GROWTH];ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CTORS_LOOKUP_GROWTH]];ALL_TAC] THEN
  SUBGOAL_THEN `source_etaNames(source_flattenEnv base)(source_flattenEnv base) /\ source_etaValues S cval(source_flattenEnv base)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_ACCEPTED_FOLD_ETA_NAMES];ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE;SOURCE_STRUCTURE_LAWS]];ALL_TAC] THEN
  SUBGOAL_THEN `!n ci phi us. Env_find(source_flattenEnv base)n=SOME ci ==>
    source_projectionHead S reading installed phi n us=source_projectionHead S cval(source_flattenEnv base)phi n us` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_ACCEPTED_PRIOR_INSTALLED_HEAD THEN
    MAP_EVERY EXISTS_TAC[`source_core mode`;`p:source_block_shape`;`isRec:bool`;`source_core mode`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`ci:constant_info`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `out=source_consBlockInds p1 isRec cvs 0(source_flattenEnv base) /\ source_nameNodup(MAP cv_name cvs)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN;SOURCE_BLOCK_INDS_NAMES];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_ETA_VALUES_FAMILIES] THEN
  MAP_EVERY X_GEN_TAC[`tn:kname`;`former:constant_val`;`caps:ind_caps`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `Env_find out tn=SOME(CIIndAll former caps)` ASSUME_TAC THENL
   [UNDISCH_TAC `Env_find installed tn=SOME(CIIndAll former caps)` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[SOURCE_CTORS_INDUCTIVE_OLD];ALL_TAC] THEN
  MP_TAC(SPECL[`cvs:constant_val list`;`p1:source_block_shape`;`isRec:bool`;`0`;`source_flattenEnv base`;
    `tn:kname`;`former:constant_val`;`caps:ind_caps`]SOURCE_FORMERS_LOOKUP_ORIGIN) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN REWRITE_TAC[ADD_CLAUSES] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THENL
   [MATCH_MP_TAC SOURCE_OLD_ETA_FAMILY THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`source_flattenEnv base`] THEN ASM_REWRITE_TAC[];
    ASM_CASES_TAC `isRec:bool` THENL
     [REWRITE_TAC[SOURCE_ETA_FAMILY] THEN ASM_MESON_TAC[SOURCE_BLOCK_ETA_LAYOUT];ALL_TAC] THEN
    SUBGOAL_THEN `~source_blockRawRec p1` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
      `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`allouts:((source_nest_kind list#kexpr)list)list`;
      `rootst:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`;`m:num`;`former:constant_val`;
      `reading:kname->(kname->num)->V`;`installed:kenv`]SOURCE_CONTAINER_HISTORY_ACCEPTED_INSTALLED_ETA_FAMILY) THEN ASM_REWRITE_TAC[]]);;
let source_container_history_recursive_ctor_eta_state_theorems=["SOURCE_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTOR_ETA",SOURCE_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTOR_ETA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSIVE CTOR ETA VERIFIED] %s\n%!" name)source_container_history_recursive_ctor_eta_state_theorems;;
