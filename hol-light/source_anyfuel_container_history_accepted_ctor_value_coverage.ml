(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_container_history_accepted_ctor_values;;
open Source_anyfuel_prefix;;
open Source_block_shape;;
open Source_container_history_accepted_ctor_value_coverage;;
open Source_container_history_accepted_ctor_values;;
open Source_container_history_accepted_operator_bounds;;
open Source_container_history_accepted_recursive_installed_state;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_ctor_model_fold;;
open Source_ctor_retained_names;;
open Source_stored_ctor_values;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_VALUE_COVERAGE = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st iws blocks.
   source_lfpCtorValueCoverage S cval(source_flattenEnv base)blocks /\
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_nameNodup(source_memberNames p) /\ source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockLevelParams p /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   source_lfpCtorValueCoverage S
    (source_recordedCtorReadings S cval(source_flattenEnv base)
      (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out ctx iws p1 outs)
    (source_consBlockCtors(source_bs_nP p1)css out)
    (APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_LFP_CTOR_VALUE_COVERAGE_APPEND THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CTOR_VALUE_COVERAGE_RETAINED THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`source_flattenEnv base`] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1)` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
    REWRITE_TAC[SOURCE_BLOCK_CTORS_FLAT;GSYM SOURCE_BLOCK_ALL_CTORS] THEN
    MATCH_MP_TAC SOURCE_ACCEPTED_CTORS_PRIOR_NAMES THEN
    MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`p:source_block_shape`;`isRec:bool`;`source_pureKnot mode anyFuel`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_VALUES THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`pins:nat_pin_set list`;`p:source_block_shape`;`isRec:bool`;
      `hs:kexpr list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[]]);;
let source_anyfuel_container_history_accepted_ctor_value_coverage_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_VALUE_COVERAGE",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_VALUE_COVERAGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_accepted_ctor_value_coverage_theorems;;
