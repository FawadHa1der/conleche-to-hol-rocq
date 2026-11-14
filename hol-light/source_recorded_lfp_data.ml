(* The stored datum for an actual normalized block uses the existing raw
   recordedFields/results and the same concrete constructor operator.
   Nothing is chosen from a carrier's membership or from its normal form. *)
open Con_leche;;
open Source_recorded_operator_bounds;;
open Source_recursive_candidate_frames;;
open Source_stored_lfp_data;;
let SOURCE_RECORDED_LFP_DATA = new_definition
 `source_recordedLfpData S cval env ctx iws p outs=SourceLfpDatum
   (source_ctxNames ctx)(source_ctxLps ctx)(LENGTH(source_ctxNames ctx))(source_ctxSort ctx)
   (source_formerParameters(source_ctxNumParams ctx)(source_contextFormer ctx 0))
   (\m. source_formerParameters(source_ctxNumParams ctx)(source_contextFormer ctx m))
   (source_contextIndices ctx)iws(source_recordedFields ctx p outs)(source_recordedResults ctx p outs)
   (\m. MAP(\c. cv_name(FST c))(source_ms_ctors(source_blockMemberAt p m)))env cval
   (\phi params. source_ctorOperator S cval env phi(Level_eval phi(source_ctxSort ctx))(iws phi)
     (\m. source_fieldTower S cval env phi params(iws phi m)(source_contextIndices ctx m))
     (source_candidateFrame S cval env phi params(LENGTH(source_ctxNames ctx))(source_contextIndices ctx)(iws phi))
     (source_recordedFields ctx p outs)(source_recordedResults ctx p outs))
   (\phi m j xs. source_injection S(Level_eval phi(source_ctxSort ctx))j xs)`;;
let SOURCE_RECORDED_LFP_RAW = prove
 (`!S cval env ctx iws p outs.
   source_lfpNames(source_recordedLfpData S cval env ctx iws p outs)=source_ctxNames ctx /\
   source_lfpWidth(source_recordedLfpData S cval env ctx iws p outs)=
     source_lfpMembers(source_recordedLfpData S cval env ctx iws p outs) /\
   source_lfpFields(source_recordedLfpData S cval env ctx iws p outs)=source_recordedFields ctx p outs /\
   source_lfpResults(source_recordedLfpData S cval env ctx iws p outs)=source_recordedResults ctx p outs /\
   source_lfpFrozenEnv(source_recordedLfpData S cval env ctx iws p outs)=env /\
   source_lfpFrozenValues(source_recordedLfpData S cval env ctx iws p outs)=cval`,
  REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_NAMES;SOURCE_LFP_WIDTH;SOURCE_LFP_MEMBERS;
    SOURCE_LFP_FIELDS;SOURCE_LFP_RESULTS;SOURCE_LFP_FROZENENV;SOURCE_LFP_FROZENVALUES]);;
let SOURCE_RECORDED_LFP_FRAME_BASE = prove
 (`!S cval env ctx iws p outs phi params.
   source_lfpFrame S(source_recordedLfpData S cval env ctx iws p outs)phi params=
   source_candidateFrame S cval env phi params(LENGTH(source_ctxNames ctx))(source_contextIndices ctx)(iws phi)`,
  REWRITE_TAC[FUN_EQ_THM;SOURCE_LFP_FRAME;SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_FROZENVALUES;
   SOURCE_LFP_FROZENENV;SOURCE_LFP_MEMBERS;SOURCE_LFP_NAMES;SOURCE_LFP_INDICES;
   SOURCE_LFP_INDEXLEVEL;SOURCE_CANDIDATE_FRAME]);;
let SOURCE_RECORDED_LFP_INDEX = prove
 (`!S cval env ctx iws p outs phi base values.
   source_lfpIndexSpace S(source_recordedLfpData S cval env ctx iws p outs)phi(source_consValues values base)=
   source_acceptedIndexSpace S cval env phi ctx base values(iws phi)`,
  REWRITE_TAC[SOURCE_LFP_INDEX_SPACE;SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_FROZENVALUES;
   SOURCE_LFP_FROZENENV;SOURCE_LFP_INDEXLEVEL;SOURCE_LFP_INDICES;SOURCE_ACCEPTED_INDEX_SPACE]);;
let SOURCE_RECORDED_LFP_FRAME = prove
 (`!S cval env ctx iws p outs phi base values X.
   source_lfpFrame S(source_recordedLfpData S cval env ctx iws p outs)phi(source_consValues values base)X=
   source_acceptedFrame S cval env phi ctx base values(iws phi)X`,
  REWRITE_TAC[SOURCE_LFP_FRAME;SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_FROZENVALUES;SOURCE_LFP_FROZENENV;
   SOURCE_LFP_MEMBERS;SOURCE_LFP_NAMES;SOURCE_LFP_INDICES;SOURCE_LFP_INDEXLEVEL;SOURCE_ACCEPTED_FRAME]);;
let SOURCE_RECORDED_LFP_CARRIER = prove
 (`!S cval env ctx iws p outs phi base values.
   source_lfpCarrier S(source_recordedLfpData S cval env ctx iws p outs)phi(source_consValues values base)=
   source_acceptedCarrier S cval env phi ctx base values(iws phi)(source_recordedFields ctx p outs)(source_recordedResults ctx p outs)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `source_candidateFrame S cval env phi(source_consValues values base)
    (LENGTH(source_ctxNames ctx))(source_contextIndices ctx)(iws phi)=
    source_acceptedFrame S cval env phi ctx base values(iws phi)` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;SOURCE_CANDIDATE_FRAME;SOURCE_ACCEPTED_FRAME];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_LFP_CARRIER;SOURCE_RECORDED_LFP_INDEX;SOURCE_ACCEPTED_CARRIER;SOURCE_CTOR_CARRIER;
   SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_LEVEL;SOURCE_LFP_SORT;SOURCE_LFP_WIDTH;SOURCE_LFP_OPERATOR;
   SOURCE_CANDIDATE_FRAME;SOURCE_ACCEPTED_FRAME;SOURCE_ACCEPTED_INDEX_SPACE]);;
let SOURCE_RECORDED_LFP_OPERATOR = prove
 (`!S cval env ctx iws p outs phi params.
   source_lfpOperator(source_recordedLfpData S cval env ctx iws p outs)phi params=
   source_ctorOperator S cval env phi(Level_eval phi(source_ctxSort ctx))(iws phi)
    (source_lfpIndexSpace S(source_recordedLfpData S cval env ctx iws p outs)phi params)
    (source_lfpFrame S(source_recordedLfpData S cval env ctx iws p outs)phi params)
    (source_recordedFields ctx p outs)(source_recordedResults ctx p outs)`,
  REWRITE_TAC[SOURCE_RECORDED_LFP_FRAME_BASE] THEN
  REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_OPERATOR;SOURCE_LFP_INDEX_SPACE;SOURCE_LFP_FRAME;
   SOURCE_LFP_FROZENVALUES;SOURCE_LFP_FROZENENV;SOURCE_LFP_INDEXLEVEL;SOURCE_LFP_INDICES;
   SOURCE_LFP_MEMBERS;SOURCE_LFP_NAMES;SOURCE_CANDIDATE_FRAME]);;
let SOURCE_RECORDED_LFP_FRAME_AT = prove
 (`!S cval env ctx iws p outs phi base values.
   source_lfpFrame S(source_recordedLfpData S cval env ctx iws p outs)phi(source_consValues values base)=
   source_acceptedFrame S cval env phi ctx base values(iws phi)`,
  REWRITE_TAC[FUN_EQ_THM;SOURCE_RECORDED_LFP_FRAME]);;
let SOURCE_RECORDED_LFP_OPERATOR_AT = prove
 (`!S cval env ctx iws p outs phi base values.
   source_lfpOperator(source_recordedLfpData S cval env ctx iws p outs)phi(source_consValues values base)=
   source_ctorOperator S cval env phi(Level_eval phi(source_ctxSort ctx))(iws phi)
    (source_acceptedIndexSpace S cval env phi ctx base values(iws phi))
    (source_acceptedFrame S cval env phi ctx base values(iws phi))
    (source_recordedFields ctx p outs)(source_recordedResults ctx p outs)`,
  REWRITE_TAC[SOURCE_RECORDED_LFP_OPERATOR;SOURCE_RECORDED_LFP_FRAME_AT;SOURCE_RECORDED_LFP_INDEX]);;
let SOURCE_RECORDED_LFP_PARAM_SAT = prove
 (`!S cval env ctx iws p outs phi params.
   source_lfpParamSat S(source_recordedLfpData S cval env ctx iws p outs)phi params <=>
   ?base values. params=source_consValues values base /\
    source_spineFit S cval env phi base(source_lfpParams(source_recordedLfpData S cval env ctx iws p outs))values`,
  REWRITE_TAC[SOURCE_LFP_PARAM_SAT;SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_FROZENVALUES;SOURCE_LFP_FROZENENV]);;
let source_recorded_lfp_data_theorems=[
 "SOURCE_RECORDED_LFP_RAW",SOURCE_RECORDED_LFP_RAW;
 "SOURCE_RECORDED_LFP_FRAME_BASE",SOURCE_RECORDED_LFP_FRAME_BASE;
 "SOURCE_RECORDED_LFP_INDEX",SOURCE_RECORDED_LFP_INDEX;
 "SOURCE_RECORDED_LFP_FRAME",SOURCE_RECORDED_LFP_FRAME;
 "SOURCE_RECORDED_LFP_CARRIER",SOURCE_RECORDED_LFP_CARRIER;
 "SOURCE_RECORDED_LFP_OPERATOR",SOURCE_RECORDED_LFP_OPERATOR;
 "SOURCE_RECORDED_LFP_FRAME_AT",SOURCE_RECORDED_LFP_FRAME_AT;
 "SOURCE_RECORDED_LFP_OPERATOR_AT",SOURCE_RECORDED_LFP_OPERATOR_AT;
 "SOURCE_RECORDED_LFP_PARAM_SAT",SOURCE_RECORDED_LFP_PARAM_SAT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED LFP DATA VERIFIED] %s\n%!" name)source_recorded_lfp_data_theorems;;
