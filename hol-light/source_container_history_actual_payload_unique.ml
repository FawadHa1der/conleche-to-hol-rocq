(* Native-safe adaptation: all checker services are derived from the actual
   complete container history; no broad legacy history premise is imported. *)
(* The accepted block constructs every semantic checker service used in
   erased-payload recovery; only the actual stored row companions and
   fitted semantic arguments are selected by the caller. *)
open Con_leche;;
open Source_container_history_services;;
open Source_container_static_state;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_history_installed_state;;
open Source_container_history_actual_recovery_model;;
open Source_recorded_payload_unique;;
let SOURCE_CONTAINER_HISTORY_ACTUAL_ERASED_PAYLOAD_UNIQUE = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws blocks D phi m j cv nf values idx xs ys.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv base)cval blocks /\
   source_blockLevelParams p /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_nameNodup(source_memberNames p) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css outs=INR T /\
   D=source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))j=SOME(cv,nf) /\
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
  MP_TAC(SPEC_ALL SOURCE_CONTAINER_HISTORY_ACTUAL_RECORDED_RECOVERY_MODEL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv base`;`source_core mode`;`p:source_block_shape`;`isRec:bool`;
    `out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`;`D:source_lfp_datum`;`phi:kname->num`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;
    `values:V list`;`idx:V`;`xs:V list`;`ys:V list`]SOURCE_RECORDED_PAYLOAD_UNIQUE) THEN ASM_REWRITE_TAC[]);;
let source_container_history_actual_payload_unique_theorems=["SOURCE_CONTAINER_HISTORY_ACTUAL_ERASED_PAYLOAD_UNIQUE",SOURCE_CONTAINER_HISTORY_ACTUAL_ERASED_PAYLOAD_UNIQUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL PAYLOAD UNIQUE VERIFIED] %s\n%!" name)source_container_history_actual_payload_unique_theorems;;
