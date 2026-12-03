(* The preceding accepted environment may contain earlier generated recursors.
   Its actual historical checker services are used throughout this proof. *)
(* Actual checked constructor normal forms construct the stored domain
   companion for arbitrary primitive candidate tuples, including recursive
   blocks. The datum retains the same prior environment and field table. *)
open Con_leche;;
open Source_container_history_services;;
open Source_accepted_root_records;;
open Source_container_history_accepted_stored_lfp;;
open Source_nest_records;;
open Source_recorded_lfp_data;;
open Source_stored_lfp_data;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_ctor_history_install;;
open Source_stored_lfp_ctor_domains;;
open Source_recorded_lfp_signature;;
open Source_container_history_accepted_candidate_domains;;
let SOURCE_CONTAINER_HISTORY_RECORDED_LFP_HEADER = prove
 (`!S cval env ctx iws p outs phi.
   source_lfpLparams(source_recordedLfpData S cval env ctx iws p outs)=source_ctxLps ctx /\
   source_lfpMembers(source_recordedLfpData S cval env ctx iws p outs)=LENGTH(source_ctxNames ctx) /\
   source_lfpWidth(source_recordedLfpData S cval env ctx iws p outs)=LENGTH(source_ctxNames ctx) /\
   source_lfpLevel(source_recordedLfpData S cval env ctx iws p outs)phi=Level_eval phi(source_ctxSort ctx)`,
  REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_LPARAMS;SOURCE_LFP_MEMBERS;SOURCE_LFP_NAMES;
   SOURCE_LFP_WIDTH;SOURCE_LFP_LEVEL;SOURCE_LFP_SORT]);;
let SOURCE_CONTAINER_HISTORY_ACCEPTED_RECORDED_LFP_DOMAIN = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws m j fs.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p1 outs m)j=SOME fs ==>
   ?cv nf. source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))j=SOME(cv,nf) /\
    source_lfpCtorDomain S(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)m j cv nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?first. source_nthOption(cvs:constant_val list)0=SOME first`
   (X_CHOOSE_THEN `first:constant_val` ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_FIRST];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpParams(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)=
    source_formerParameters(source_bs_nP p)first` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_STORED_LFP_PARAMETERS];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_lfpParams(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs))=
    source_ctxNumParams ctx` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RECORDED_LFP_PARAMETER_COUNT];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx /\ LENGTH(hs:kexpr list)=LENGTH(source_ctxNames ctx)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY];ALL_TAC] THEN
  SUBGOAL_THEN `source_boundVariables(APPEND(source_ctxParams ctx)hs)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_FORMER_BINDINGS THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`source_core mode`;`pins:nat_pin_set list`;`base:source_full_env`;
     `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`outs:((source_nest_kind list#kexpr)list)list`;
    `st:source_nest_state`;`m:num`;`j:num`;`fs:kexpr list`]SOURCE_CONTAINER_HISTORY_ACCEPTED_CANDIDATE_DOMAIN_FIELDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:constant_val#num`(X_CHOOSE_THEN `q:source_nest_kind list#kexpr`
   (X_CHOOSE_THEN `crest:kexpr` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC[`FST(c:constant_val#num)`;`SND(c:constant_val#num)`] THEN ASM_REWRITE_TAC[PAIR] THEN
  REWRITE_TAC[SOURCE_LFP_CTOR_DOMAIN] THEN MAP_EVERY EXISTS_TAC[`source_ctxParams ctx`;`hs:kexpr list`;`crest:kexpr`] THEN
  SUBGOAL_THEN `LENGTH(source_lfpParams(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs))+
    source_lfpMembers(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)=source_hiAt ctx 0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_CONTAINER_HISTORY_RECORDED_LFP_HEADER;SOURCE_HI_AT;ADD_CLAUSES];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_CONTAINER_HISTORY_RECORDED_LFP_HEADER;SOURCE_RECORDED_LFP_RAW] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`phi:kname->num`;`params:num->V`;`X:num->V`;`nextfs:kexpr list`;`vs:kexpr list`;`tail:kexpr`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `nextfs:kexpr list=fs` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  UNDISCH_TAC `source_lfpParamSat S(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)phi params` THEN
  REWRITE_TAC[SOURCE_RECORDED_LFP_PARAM_SAT] THEN
  ONCE_REWRITE_TAC[ASSUME `source_lfpParams(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)=
    source_formerParameters(source_bs_nP p)first`] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `values:V list`(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THEN
  REWRITE_TAC[SOURCE_RECORDED_LFP_FRAME] THEN
  ASM_MESON_TAC[SOURCE_RECORDED_LFP_INDEX]);;
let source_container_history_recorded_lfp_ctor_domains_theorems=[
 "SOURCE_CONTAINER_HISTORY_RECORDED_LFP_HEADER",SOURCE_CONTAINER_HISTORY_RECORDED_LFP_HEADER;
 "SOURCE_CONTAINER_HISTORY_ACCEPTED_RECORDED_LFP_DOMAIN",SOURCE_CONTAINER_HISTORY_ACCEPTED_RECORDED_LFP_DOMAIN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED LFP CTOR DOMAINS VERIFIED] %s\n%!" name)source_container_history_recorded_lfp_ctor_domains_theorems;;
