(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_container_history_recursive_ctor_capabilities;;
open Source_anyfuel_container_history_recursive_ctor_eta_build_state;;
open Source_anyfuel_container_history_recursive_ctor_eta_state;;
open Source_anyfuel_container_history_recursive_ctor_model;;
open Source_anyfuel_container_history_recursive_ctor_old_structure;;
open Source_anyfuel_prefix;;
open Source_block_shape;;
open Source_container_history_accepted_operator_bounds;;
open Source_container_history_recursive_ctor_capabilities;;
open Source_container_history_recursive_ctor_eta_build_state;;
open Source_container_history_recursive_ctor_eta_state;;
open Source_container_history_recursive_ctor_model;;
open Source_container_history_recursive_ctor_old_structure;;
open Source_container_history_recursive_ctor_state;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_container_lfp_state;;
open Source_ctor_model_fold;;
open Source_ctor_runtime_shape;;
open Source_former_runtime_shape;;
open Source_structure_invariant;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTORS_STATE = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel allouts rootst iws first blocks.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\ source_nestUniform ctx css=INR T /\
   source_lfpContainerSupportedState S(source_flattenEnv base)cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage(source_flattenEnv base)blocks /\
   source_lfpCtorReturnGuardCoverage(source_flattenEnv base)blocks /\
   source_lfpCtorResultCoverage(source_flattenEnv base)blocks /\ source_lfpFieldBoundCoverage S blocks /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first ==>
   source_containerHistoryState S
    (source_recordedCtorReadings S cval(source_flattenEnv base)
     (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts)
    (source_consBlockCtors(source_bs_nP p1)css out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`allouts:((source_nest_kind list#kexpr)list)list`;
    `rootst:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`;`blocks:source_lfp_datum list`]SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTORS_MODEL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`allouts:((source_nest_kind list#kexpr)list)list`;
    `rootst:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`;`blocks:source_lfp_datum list`]SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTOR_CERTIFICATES) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`allouts:((source_nest_kind list#kexpr)list)list`;
    `rootst:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`]SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTOR_OLD_STRUCTURE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
  SUBGOAL_THEN `source_consBlockCtors(source_bs_nP p1)css out=source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_BLOCK_CTORS_FLAT;SOURCE_BLOCK_ALL_CTORS];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`allouts:((source_nest_kind list#kexpr)list)list`;
    `rootst:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`;
    `source_recordedCtorReadings S cval(source_flattenEnv base)
      (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts`;
    `source_consBlockCtors(source_bs_nP p1)css out`]SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTOR_ETA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_runtimeIotaShape out` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`source_flattenEnv base`;`p:source_block_shape`;`isRec:bool`;
      `out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`]SOURCE_CHECKED_FORMERS_RUNTIME_SHAPE) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE];ALL_TAC] THEN
  SUBGOAL_THEN `source_runtimeIotaShape(source_consBlockCtors(source_bs_nP p1)css out)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`out:kenv`;`out:kenv`;`p1:source_block_shape`;
      `source_zip(source_bs_members p1)(cvs:constant_val list)`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;
      `source_bs_nP p1`]SOURCE_CTORS_RUNTIME_SHAPE) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`allouts:((source_nest_kind list#kexpr)list)list`;
    `rootst:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`;
    `source_recordedCtorReadings S cval(source_flattenEnv base)
      (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts`;
    `source_consBlockCtors(source_bs_nP p1)css out`]SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTOR_ETA_BUILD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE];DISCH_TAC] THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_STATE;SOURCE_STRUCTURE_LAWS] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_anyfuel_container_history_recursive_ctor_state_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTORS_STATE",SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTORS_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_recursive_ctor_state_theorems;;
