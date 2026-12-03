(* Concrete conclusions of the simultaneous executed positivity induction. *)
open Con_leche;;
open Source_positivity_simultaneous_mono;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_frame_origin;;
let SOURCE_POS_INST_FIELD_MONO = prove
 (`!S cval env phi r ctx blocks prog d kb e kind nf ts rel.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_lfpStoredRecords S env cval blocks /\ source_posFormerScope env blocks(source_ctxNames ctx) /\
   source_lfpShapeCoverage blocks /\ source_lfpCtorSyntaxCoverage env blocks /\
   source_lfpCtorReturnGuardCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   source_posInstDeriv r env ctx(SourcePosField prog d kb e kind nf)ts /\
   source_frame d e /\ source_posMonoContext S ctx prog d rel /\
   source_nestedVariableTypes S cval env phi rel d e ==>
   source_monoOn S cval env phi rel(source_readAt d e)`,
  MESON_TAC[SOURCE_POS_INST_DERIV_MONO;SOURCE_POS_MONO_J]);;
let SOURCE_POS_INST_TELE_MONO = prove
 (`!S cval env phi r ctx blocks prog base n j cur ks nds body ts rel.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_lfpStoredRecords S env cval blocks /\ source_posFormerScope env blocks(source_ctxNames ctx) /\
   source_lfpShapeCoverage blocks /\ source_lfpCtorSyntaxCoverage env blocks /\
   source_lfpCtorReturnGuardCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   source_posInstDeriv r env ctx(SourcePosTele prog base n j cur ks nds body)ts /\
   source_frame(base+j)cur /\ source_posMonoContext S ctx prog(base+j)rel /\
   source_nestedVariableTypes S cval env phi rel(base+j)cur ==>
   source_teleMono S cval env phi rel(source_readFields(base+j)nds)`,
  MESON_TAC[SOURCE_POS_INST_DERIV_MONO;SOURCE_POS_MONO_J]);;
let SOURCE_POS_INST_FRAME_MONO = prove
 (`!S cval env phi r ctx blocks prog us ds grp ts.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_lfpStoredRecords S env cval blocks /\ source_posFormerScope env blocks(source_ctxNames ctx) /\
   source_lfpShapeCoverage blocks /\ source_lfpCtorSyntaxCoverage env blocks /\
   source_lfpCtorReturnGuardCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   source_posInstDeriv r env ctx(SourcePosFrame prog us ds grp)ts ==>
   source_posFrameMono S cval env phi ctx prog us ds grp`,
  MESON_TAC[SOURCE_POS_INST_DERIV_MONO;SOURCE_POS_MONO_J]);;
let source_positivity_instantiated_monotone_theorems=[
 "SOURCE_POS_INST_FIELD_MONO",SOURCE_POS_INST_FIELD_MONO;
 "SOURCE_POS_INST_TELE_MONO",SOURCE_POS_INST_TELE_MONO;
 "SOURCE_POS_INST_FRAME_MONO",SOURCE_POS_INST_FRAME_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INSTANTIATED MONOTONE VERIFIED] %s\n%!" name)source_positivity_instantiated_monotone_theorems;;
