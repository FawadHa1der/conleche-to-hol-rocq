(* Actual accepted constructor rows recover their erased stored payloads.
   The checker call, universe list, retained readings and raw parameter
   fit are constructed here from the executed block checks. *)
open Con_leche;;
open Source_recorded_ctor_check;;
open Source_stored_checked_payload_unique;;
open Source_resolution_fields;;
let SOURCE_RECORDED_PAYLOAD_UNIQUE = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws outs D phi css sorts m j cv nf values idx xs ys.
   SetTheory S /\ GradedEnvModel S env cval /\ (!v. source_callsSound S cval env v r) /\
   source_callsSound S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out phi r /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockLevelParams p /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors r out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   D=source_recordedLfpData S cval env ctx iws p1 outs /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))j=SOME(cv,nf) /\
   source_lfpFormerRecord S D out(source_recordedFormerReadings S cval env ctx iws p1 outs cvs) /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\
   source_lfpCtorCanonicalSupport D cv /\ source_lfpCtorResult D m j cv nf /\ source_lfpCtorReturnGuard D m cv nf /\
   Level_substFn phi(source_lfpLparams D)(MAP LParam(source_lfpLparams D))=phi /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
    (\i. st_empty S)(source_lfpParams D)values /\ source_bs_large p1 /\ Level_eval phi(source_lfpSort D)=0 /\
   ~(source_lfpIndexLevel D phi m=0) /\
   source_lfpFit S D phi(source_consValues values(\i. st_empty S))
    (source_lfpCarrier S D phi(source_consValues values(\i. st_empty S)))m idx j xs /\
   source_lfpFit S D phi(source_consValues values(\i. st_empty S))
    (source_lfpCarrier S D phi(source_consValues values(\i. st_empty S)))m idx j ys ==>
   xs=ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`p:source_block_shape`;`isRec:bool`;
    `out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`;`D:source_lfp_datum`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`]
    SOURCE_RECORDED_CTOR_CHECK) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cvTa:constant_val`(X_CHOOSE_THEN `checked:constant_val#klevel list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_spineFit S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out phi
    (\i. st_empty S)(source_formerParameters(LENGTH(source_lfpParams D))cv)values` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`p:source_block_shape`;`isRec:bool`;
      `out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`;`D:source_lfp_datum`;`phi:kname->num`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;
      `\i:num. st_empty S`;`values:V list`]SOURCE_RECORDED_ROW_PARAMETER_FIT) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_nameNodup(source_lfpLparams D)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX];ALL_TAC] THEN
  SUBGOAL_THEN `source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
    (source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_FROZENVALUES;SOURCE_LFP_FROZENENV;SOURCE_RECORDED_FORMER_READINGS] THEN
    ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_RETAINED];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;
    `source_recordedFormerReadings S cval env ctx iws p1 outs cvs`;`out:kenv`;`phi:kname->num`;`values:V list`;
    `r:source_calls`;`out:kenv`;`cv_name(source_ms_cvT(source_blockMemberAt p1 m))`;`LENGTH(source_lfpIndices D m)`;
    `source_bs_isProp p1`;`cvTa:constant_val`;`checked:constant_val#klevel list`;`idx:V`;`xs:V list`;`ys:V list`]
    SOURCE_LFP_CHECKED_PAYLOAD_UNIQUE) THEN ASM_REWRITE_TAC[]);;
let source_recorded_payload_unique_theorems=["SOURCE_RECORDED_PAYLOAD_UNIQUE",SOURCE_RECORDED_PAYLOAD_UNIQUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED PAYLOAD UNIQUE VERIFIED] %s\n%!" name)source_recorded_payload_unique_theorems;;
