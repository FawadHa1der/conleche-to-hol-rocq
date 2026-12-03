(* The preceding accepted environment may contain earlier generated recursors.
   Its actual historical checker services are used throughout this proof. *)
(* Actual accepted nonrecursive declarations construct the retained core
   of their unchanged normalized operator.  Accessibility, maps and the
   fibre law are all discharged here; no fixed-point witness is supplied. *)
open Con_leche;;
open Source_container_history_services;;
open Source_accepted_candidate;;
open Source_accepted_root_records;;
open Source_former_positions;;
open Source_container_history_accepted_operator_bounds;;
open Source_nest_records;;
open Source_recorded_lfp_core;;
open Source_recorded_lfp_data;;
open Source_stored_lfp_access;;
open Source_stored_lfp_data;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_ctor_history_install;;
open Source_recorded_constructor;;
open Source_recorded_lfp_nonrecursive;;
let SOURCE_CONTAINER_HISTORY_ACCEPTED_STORED_LFP_PARAMETERS = prove
 (`!S cval env ctx iws p1 outs r p isRec out cvs hs first.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ source_nthOption cvs 0=SOME first ==>
   source_lfpParams(source_recordedLfpData S cval env ctx iws p1 outs)=source_formerParameters(source_bs_nP p)first`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNumParams ctx=source_bs_nP p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
   `p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`0`;`first:constant_val`]SOURCE_ACCEPTED_CONTEXT_POSITION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_contextFormer ctx 0=first` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTEXT_FORMER_FOUND];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_PARAMS]);;
let SOURCE_CONTAINER_HISTORY_ACCEPTED_NONRECURSIVE_LFP_CORE = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws first.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css outs=INR T /\
   source_nthOption cvs 0=SOME first ==>
   source_lfpCore S(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNames ctx=source_memberNames p1` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpParams(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)=
    source_formerParameters(source_bs_nP p)first` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CONTAINER_HISTORY_ACCEPTED_STORED_LFP_PARAMETERS THEN
    MAP_EVERY EXISTS_TAC[`source_core mode`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`hs:kexpr list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL2(ALL2(source_ctorRecordClosed(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)))
    (MAP source_ms_ctors(source_bs_members p1))outs` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ds:kdeclaration list`;`source_core mode`;`pins:nat_pin_set list`;`base:source_full_env`;
     `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
     `source_core mode`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;
     `outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`]SOURCE_ACCEPTED_NONRECURSIVE_ROOT_RECORDS) THEN
    ASM_REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_CORE] THEN MAP_EVERY X_GEN_TAC[`phi:kname->num`;`params:num->V`] THEN
  REWRITE_TAC[SOURCE_RECORDED_LFP_PARAM_SAT] THEN
  ONCE_REWRITE_TAC[ASSUME `source_lfpParams(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)=
    source_formerParameters(source_bs_nP p)first`] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `values:V list`
    (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_LFP_OPERATOR_AT;SOURCE_RECORDED_LFP_INDEX] THEN
    REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_LEVEL;SOURCE_LFP_SORT;SOURCE_LFP_WIDTH] THEN
    MATCH_MP_TAC SOURCE_RECORDED_OPERATOR_MAPS THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL SOURCE_CONTAINER_HISTORY_ACCEPTED_RECORDED_FIELD_BOUND) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_RECORDED_LFP_NO_HOLES_ACCESSIBLE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_RECORDED_LFP_FIBRE THEN ASM_REWRITE_TAC[]]);;
let source_container_history_accepted_stored_lfp_theorems=[
 "SOURCE_CONTAINER_HISTORY_ACCEPTED_STORED_LFP_PARAMETERS",SOURCE_CONTAINER_HISTORY_ACCEPTED_STORED_LFP_PARAMETERS;
 "SOURCE_CONTAINER_HISTORY_ACCEPTED_NONRECURSIVE_LFP_CORE",SOURCE_CONTAINER_HISTORY_ACCEPTED_NONRECURSIVE_LFP_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED STORED LFP VERIFIED] %s\n%!" name)source_container_history_accepted_stored_lfp_theorems;;
