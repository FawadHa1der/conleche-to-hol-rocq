(* The constructed recursive core supplies constructor introduction at the
   unchanged recorded carrier, using its actual raw fit and parameter frame. *)
open Con_leche;;
open Source_stored_lfp_access;;
open Source_recorded_lfp_data;;
let SOURCE_RECURSIVE_RECORDED_CONSTRUCTOR_MEMBER = prove
 (`!S cval env phi ctx rho values iws p outs m idx j fs xs.
   SetTheory S /\ source_lfpCore S(source_recordedLfpData S cval env ctx iws p outs) /\
   source_lfpParamSat S(source_recordedLfpData S cval env ctx iws p outs)phi(source_consValues values rho) /\
   m<LENGTH(source_ctxNames ctx) /\ st_mem S idx(source_acceptedIndexSpace S cval env phi ctx rho values(iws phi)m) /\
   source_ctorFitsAt S cval env phi(iws phi)(source_acceptedFrame S cval env phi ctx rho values(iws phi))
    (source_recordedFields ctx p outs)(source_recordedResults ctx p outs)
    (source_acceptedCarrier S cval env phi ctx rho values(iws phi)(source_recordedFields ctx p outs)(source_recordedResults ctx p outs))m idx j fs xs ==>
   st_mem S(source_injection S(Level_eval phi(source_ctxSort ctx))j xs)
    (st_app S(source_acceptedCarrier S cval env phi ctx rho values(iws phi)(source_recordedFields ctx p outs)(source_recordedResults ctx p outs)m)idx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`source_recordedLfpData S cval env ctx iws p outs`;`phi:kname->num`;
   `source_consValues values rho`;`m:num`;`idx:V`;`source_injection S(Level_eval phi(source_ctxSort ctx))j xs`]
    SOURCE_LFP_CORE_CARRIER_CASE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_INDEX] THEN
    ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_WIDTH];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_RECORDED_LFP_CARRIER] THEN
  DISCH_THEN(MATCH_MP_TAC o snd o EQ_IMP_RULE) THEN MAP_EVERY EXISTS_TAC[`j:num`;`xs:V list`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_LFP_FIT;SOURCE_RECORDED_LFP_CARRIER;SOURCE_RECORDED_LFP_FRAME_AT] THEN
    REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_FIELDS;SOURCE_LFP_RESULTS;SOURCE_LFP_FROZENVALUES;
     SOURCE_LFP_FROZENENV;SOURCE_LFP_INDEXLEVEL] THEN EXISTS_TAC `fs:kexpr list` THEN
    UNDISCH_TAC `source_ctorFitsAt S cval env phi(iws phi)(source_acceptedFrame S cval env phi ctx rho values(iws phi))
     (source_recordedFields ctx p outs)(source_recordedResults ctx p outs)
     (source_acceptedCarrier S cval env phi ctx rho values(iws phi)(source_recordedFields ctx p outs)(source_recordedResults ctx p outs))m idx j fs xs` THEN
    REWRITE_TAC[SOURCE_CTOR_FITS_AT];
    REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_INJECTION]]);;
let source_recursive_ctor_introduction_theorems=["SOURCE_RECURSIVE_RECORDED_CONSTRUCTOR_MEMBER",SOURCE_RECURSIVE_RECORDED_CONSTRUCTOR_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSIVE CTOR INTRODUCTION VERIFIED] %s\n%!" name)source_recursive_ctor_introduction_theorems;;
