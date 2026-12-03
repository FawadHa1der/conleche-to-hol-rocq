(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_container_history_ctor_eta_family;;
open Source_anyfuel_eta_names_fold;;
open Source_anyfuel_prefix;;
open Source_basis_native;;
open Source_block_formers;;
open Source_container_ctor_history_install;;
open Source_container_history_ctor_eta_family;;
open Source_container_history_ctor_eta_state;;
open Source_container_history_recursive_ctor_eta_state;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_ctor_eta_origins;;
open Source_ctor_eta_shape;;
open Source_ctor_installer_fresh;;
open Source_ctor_native_install;;
open Source_ctor_prior_heads;;
open Source_eta_family;;
open Source_eta_names_fold;;
open Source_former_results;;
open Source_resolution_lookup_growth;;
open Source_structure_invariant;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTOR_ETA = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel allouts rootst iws first reading installed.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first /\
   reading=source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts /\ installed=source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out ==> source_etaValues S reading installed`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_formersFresh out(MAP FST(source_allCtors p1))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_CTOR_LIST_FRESH THEN
    MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`source_flattenEnv base`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;
      `source_pureKnot mode anyFuel`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_lookupGrowth(source_flattenEnv base)installed` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_TRANS THEN EXISTS_TAC `out:kenv` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_LOOKUP_GROWTH];ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CTORS_LOOKUP_GROWTH]];ALL_TAC] THEN
  SUBGOAL_THEN `source_etaNames(source_flattenEnv base)(source_flattenEnv base) /\ source_etaValues S cval(source_flattenEnv base)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_ANYFUEL_ACCEPTED_FOLD_ETA_NAMES];ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE;SOURCE_STRUCTURE_LAWS]];ALL_TAC] THEN
  SUBGOAL_THEN `!n ci phi us. Env_find(source_flattenEnv base)n=SOME ci ==>
    source_projectionHead S reading installed phi n us=source_projectionHead S cval(source_flattenEnv base)phi n us` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_ACCEPTED_PRIOR_INSTALLED_HEAD THEN
    MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`p:source_block_shape`;`isRec:bool`;`source_pureKnot mode anyFuel`;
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
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`allouts:((source_nest_kind list#kexpr)list)list`;
      `rootst:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`;`m:num`;`former:constant_val`;
      `reading:kname->(kname->num)->V`;`installed:kenv`]SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_INSTALLED_ETA_FAMILY) THEN ASM_REWRITE_TAC[]]);;
let source_anyfuel_container_history_recursive_ctor_eta_state_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTOR_ETA",SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTOR_ETA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_recursive_ctor_eta_state_theorems;;
