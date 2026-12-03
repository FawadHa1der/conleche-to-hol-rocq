(* Actual generated formers append their exact datum while the operational
   scope retains native zero-parameter formers without generic injections. *)
open Con_leche;;
open Source_recorded_lfp_state;;
open Source_recorded_lfp_data;;
open Source_recorded_former_context;;
open Source_stored_lfp_state;;
open Source_container_lfp_state;;
open Source_container_former_scope;;
open Source_accepted_candidate;;
let SOURCE_RECORDED_CONTAINER_LFP_FORMER_STATE = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws outs blocks.
   SetTheory S /\ GradedEnvModel S env cval /\ (!phi. source_callsSound S cval env phi r) /\
   source_blockLevelParams p /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_nameNodup(source_memberNames p) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_lfpCore S(source_recordedLfpData S cval env ctx iws p1 outs) /\ source_lfpContainerFormerState S env cval blocks ==>
   source_lfpContainerFormerState S out(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)
    (APPEND blocks[source_recordedLfpData S cval env ctx iws p1 outs])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_CONTAINER_FORMER_STATE] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_FORMER_RECORDS_APPEND THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_RECORDED_LFP_OLD_RECORDS;
      MATCH_MP_TAC SOURCE_RECORDED_LFP_FORMER_RECORD] THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`hs:kexpr list`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_EXPANSION_SCOPE_CURRENT_APPENDED THEN
    EXISTS_TAC `source_memberNames p1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_ACCEPTED_FORMERS_EXPANSION_SCOPE THEN MAP_EVERY EXISTS_TAC
       [`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`] THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`ctx:source_nest_ctx`;
        `iws:(kname->num)->num->num`;`p1:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`]
        SOURCE_RECORDED_LFP_RAW) THEN ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT]]]);;
let source_recorded_container_lfp_state_theorems=[
 "SOURCE_RECORDED_CONTAINER_LFP_FORMER_STATE",SOURCE_RECORDED_CONTAINER_LFP_FORMER_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED CONTAINER LFP STATE VERIFIED] %s\n%!" name)source_recorded_container_lfp_state_theorems;;
