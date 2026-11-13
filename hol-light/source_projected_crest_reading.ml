(* The actual installed member application discharges canonical replacement:
   the computed crest and the original raw parameter tail have equal values. *)
open Con_leche;;
open Source_crest_type_reading;;
open Source_projected_frame_prefix;;
let SOURCE_ACCEPTED_PROJECTED_CREST_READING = prove
 (`!S cval env r p isRec out cvs p1 ctx hs first iws outs phi values cty crest vars tail fs rest.
   SetTheory S /\ source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_nthOption cvs 0=SOME first /\
   source_callsSound S cval env(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))r /\
   source_spineFit S cval env(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))(\i. st_empty S)
    (source_formerParameters(source_bs_nP p)first)values /\
   source_boundVariables(APPEND(source_ctxParams ctx)hs) /\ source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)hs cty=SOME crest /\
   source_openPisAtFvars(source_ctxNumParams ctx)cty 0=SOME(vars,tail) /\
   source_stripPis(source_ctxNumParams ctx)cty=SOME(fs,rest) ==>
   interp S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out(source_readAt(source_hiAt ctx 0)crest)
    (Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))
    (source_recordedCarrierFrame S cval env(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))
      ctx(\i. st_empty S)values iws p1 outs)=
   interp S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out rest
    (Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))(source_consValues values(\i. st_empty S))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY];ALL_TAC] THEN
  MP_TAC(SPECL[`source_ctxNames ctx`;`MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;`hs:kexpr list`;`cty:kexpr`;`crest:kexpr`;
    `source_recordedMemberValues S cval env(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))
      ctx(\i. st_empty S)values iws p1 outs`;`S:st_ops`;`source_recordedFormerReadings S cval env ctx iws p1 outs cvs`;
    `out:kenv`;`Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx))`;`source_consValues(values:V list)(\i:num. st_empty S)`;
    `vars:kexpr list`;`tail:kexpr`;`fs:kexpr list`;`rest:kexpr`]SOURCE_CREST_RAW_TAIL_READING) THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_MEMBER_VALUES_LENGTH;GSYM SOURCE_RECORDED_FRAME_VALUES] THEN
  SUBGOAL_THEN `source_ctxNumParams ctx+LENGTH(source_ctxNames ctx)=source_hiAt ctx 0` SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES];ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_PROJECTED_RECORDED_FRAME_PREFIX THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`hs:kexpr list`;`first:constant_val`] THEN ASM_REWRITE_TAC[]);;
let source_projected_crest_reading_theorems=["SOURCE_ACCEPTED_PROJECTED_CREST_READING",SOURCE_ACCEPTED_PROJECTED_CREST_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROJECTED CREST READING VERIFIED] %s\n%!" name)source_projected_crest_reading_theorems;;
