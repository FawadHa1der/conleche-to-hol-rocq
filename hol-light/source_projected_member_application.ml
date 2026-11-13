(* The actual accepted parameter agreement and common universe metadata
   discharge the member-prefix application required by crest reading. *)
open Con_leche;;
open Source_projected_member_metadata;;
open Source_recorded_frame_values;;
let SOURCE_PROJECTED_BLOCK_MEMBER_APP = prove
 (`!S cval env r p isRec out cvs p1 ctx hs first iws fields results phi rho values c m.
   SetTheory S /\ source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_nthOption cvs 0=SOME first /\
   source_callsSound S cval env(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))r /\
   source_spineFit S cval env(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))(\i. st_empty S)
    (source_formerParameters(source_bs_nP p)first)values /\ source_findIndex c(source_ctxNames ctx)=SOME m ==>
   spine_apps S(interp S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out
    (EConst c(MAP LParam(source_ctxLps ctx)))(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))rho)values=
   source_acceptedFormerAt S cval env(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))ctx(\i. st_empty S)values
    (iws(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx))))fields results m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?cv. source_nthOption cvs m=SOME cv /\ cv_name cv=c`
    (X_CHOOSE_THEN `cv:constant_val` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_MEMBER_INDEX];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(cv:constant_val)cvs` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `cv_lparams cv=source_ctxLps ctx /\ source_ctxNumParams ctx=source_bs_nP p` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_MEMBER_LEVELS;SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  SUBGOAL_THEN `c=cv_name cv` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_ACCEPTED_PROJECTED_FORMER_APP THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`p1:source_block_shape`;`hs:kexpr list`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx))`;`r:source_calls`;`p:source_block_shape`;`isRec:bool`;
    `out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`first:constant_val`;`cv:constant_val`;`\i:num. st_empty S`;`values:V list`]
     SOURCE_ACCEPTED_STORED_PARAMETER_FIT) THEN ASM_REWRITE_TAC[]);;
let SOURCE_RECORDED_PROJECTED_MEMBER_APP = prove
 (`!S cval env r p isRec out cvs p1 ctx hs first iws outs phi rho values c m.
   SetTheory S /\ source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_nthOption cvs 0=SOME first /\
   source_callsSound S cval env(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))r /\
   source_spineFit S cval env(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))(\i. st_empty S)
    (source_formerParameters(source_bs_nP p)first)values /\ source_findIndex c(source_ctxNames ctx)=SOME m ==>
   spine_apps S(interp S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out
    (EConst c(MAP LParam(source_ctxLps ctx)))(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))rho)values=
   source_acceptedFormerAt S cval env(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))ctx(\i. st_empty S)values
    (iws(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx))))
    (source_recordedFields ctx p1 outs)(source_recordedResults ctx p1 outs)m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS;SOURCE_RECORDED_FIELDS;SOURCE_RECORDED_RESULTS] THEN
  MATCH_MP_TAC SOURCE_PROJECTED_BLOCK_MEMBER_APP THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`p1:source_block_shape`;`hs:kexpr list`;`first:constant_val`] THEN ASM_REWRITE_TAC[]);;
let source_projected_member_application_theorems=[
 "SOURCE_PROJECTED_BLOCK_MEMBER_APP",SOURCE_PROJECTED_BLOCK_MEMBER_APP;
 "SOURCE_RECORDED_PROJECTED_MEMBER_APP",SOURCE_RECORDED_PROJECTED_MEMBER_APP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROJECTED MEMBER APPLICATION VERIFIED] %s\n%!" name)source_projected_member_application_theorems;;
