(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_root_records;;
open Source_accepted_stored_field_bounds;;
open Source_anyfuel_container_history_recursive_prior_bounds;;
open Source_anyfuel_prefix;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_operator_bounds;;
open Source_container_history_accepted_stored_field_bounds;;
open Source_container_history_accepted_stored_lfp;;
open Source_container_history_recursive_prior_bounds;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_recorded_lfp_data;;
open Source_recorded_lfp_signature;;
open Source_recorded_operator_bounds;;
open Source_stored_lfp_data;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_FIELD_BOUND = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st iws first phi rho values X m j fs.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css outs=INR T /\
   source_nthOption cvs 0=SOME first /\
   source_spineFit S cval(source_flattenEnv base)phi rho(source_formerParameters(source_bs_nP p)first)values /\ ~(Level_eval phi(source_ctxSort ctx)=0) /\
   c_inTupleSpace(st_core S)(Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))
    (source_acceptedIndexSpace S cval(source_flattenEnv base)phi ctx rho values(iws phi))X /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p1 outs m)j=SOME fs ==>
   source_fieldBounds S cval(source_flattenEnv base)phi
    (source_acceptedFrame S cval(source_flattenEnv base)phi ctx rho values(iws phi)X)
    (Level_eval phi(source_ctxSort ctx))fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1) /\ source_ctxNames ctx=source_memberNames p1` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT;Source_accepted_root_records.SOURCE_BLOCK_CONTEXT_GEOMETRY];ALL_TAC] THEN
  SUBGOAL_THEN `ALL2(ALL2(\c q. source_fieldBounds S cval(source_flattenEnv base)phi
    (source_acceptedFrame S cval(source_flattenEnv base)phi ctx rho values(iws phi)X)
    (Level_eval phi(source_ctxSort ctx))(source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q))))
     (css:((constant_val#num)list)list)(outs:((source_nest_kind list#kexpr)list)list)` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_PRIOR_CANDIDATE_BOUNDS) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`p1:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;
   `source_fieldBounds S cval(source_flattenEnv base)phi
    (source_acceptedFrame S cval(source_flattenEnv base)phi ctx rho values(iws phi)X)(Level_eval phi(source_ctxSort ctx))`;
   `m:num`;`j:num`;`fs:kexpr list`]SOURCE_RECORDED_FIELD_AT) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_STORED_FIELD_BOUNDS = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st iws.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css outs=INR T ==>
   source_lfpFieldBounds S(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?first. source_nthOption(cvs:constant_val list)0=SOME first`
   (X_CHOOSE_THEN `first:constant_val` ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_FIRST];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpParams(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)=
    source_formerParameters(source_bs_nP p)first` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_STORED_LFP_PARAMETERS];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_FIELD_BOUNDS] THEN
  MAP_EVERY X_GEN_TAC[`phi:kname->num`;`params:num->V`;`X:num->V`;`m:num`;`j:num`;`fs:kexpr list`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[SOURCE_RECORDED_LFP_PARAM_SAT] THEN
  ONCE_REWRITE_TAC[ASSUME `source_lfpParams(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)=
    source_formerParameters(source_bs_nP p)first`] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `values:V list`(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_RECORDED_LFP_INDEX;SOURCE_RECORDED_LFP_RAW;
    SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_LEVEL;SOURCE_LFP_SORT;SOURCE_LFP_WIDTH;SOURCE_LFP_FIELDS;SOURCE_LFP_MEMBERS;SOURCE_LFP_NAMES]) THEN
  REWRITE_TAC[SOURCE_RECORDED_LFP_FRAME;SOURCE_RECORDED_LFP_RAW;
    SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_LEVEL;SOURCE_LFP_SORT;SOURCE_LFP_FROZENVALUES;SOURCE_LFP_FROZENENV] THEN
  MP_TAC(SPECL[`S:st_ops`;
   `cval:kname->(kname->num)->V`;
   `ds:kdeclaration list`;
   `pins:nat_pin_set list`;
   `base:source_full_env`;
   `p:source_block_shape`;
   `isRec:bool`;
   `out:kenv`;
   `cvs:constant_val list`;
   `p1:source_block_shape`;
   `ctx:source_nest_ctx`;
   `hs:kexpr list`;
   `css:((constant_val#num)list)list`;
   `sorts:((klevel list)list)list`;
   `mode:source_mode`;`anyFuel:num`;
   `outs:((source_nest_kind list#kexpr)list)list`;
   `st:source_nest_state`;
   `iws:(kname->num)->num->num`;
   `first:constant_val`;
   `phi:kname->num`;
   `rho:num->V`;
   `values:V list`;
   `X:num->V`;
   `m:num`;
   `j:num`;
   `fs:kexpr list`]SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_FIELD_BOUND) THEN ASM_REWRITE_TAC[]);;
let source_anyfuel_container_history_accepted_stored_field_bounds_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_FIELD_BOUND",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_FIELD_BOUND;
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_STORED_FIELD_BOUNDS",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_STORED_FIELD_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_accepted_stored_field_bounds_theorems;;
