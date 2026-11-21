(* Exact recorded field rows and carrier frames connect the executable
   curried constructor assignment to the stored primitive injection. *)
open Con_leche;;
open Source_stored_ctor_values;;
open Source_constructor_application;;
open Source_recorded_lfp_data;;
open Source_recorded_row_exact;;
let SOURCE_RECORDED_VALUE_FIELDS = prove
 (`!ctx p outs m j cv nf ks closed fs.
   m<LENGTH(source_ctxNames ctx) /\
   source_nthOption(source_ms_ctors(source_blockMemberAt p m))j=SOME(cv,nf) /\
   source_nthOption(source_getDefault outs m[])j=SOME(ks,closed) /\
   source_nthOption(source_recordedFields ctx p outs m)j=SOME fs ==>
   fs=source_readCtorFields(source_hiAt ctx 0)nf closed`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_ms_ctors(source_blockMemberAt p m)`;`source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[]`;
    `source_hiAt ctx 0`;`j:num`;`(cv:constant_val,nf:num)`;`(ks:source_nest_kind list,closed:kexpr)`]SOURCE_CTOR_ROWS_EXACT) THEN
  ASM_REWRITE_TAC[SND] THEN STRIP_TAC THEN
  UNDISCH_TAC `source_nthOption(source_recordedFields ctx p outs m)j=SOME fs` THEN
  REWRITE_TAC[SOURCE_RECORDED_FIELDS;SOURCE_BOUNDED_CTOR_FIELDS;
    EQT_INTRO(ASSUME `m<LENGTH(source_ctxNames ctx)`);GSYM SOURCE_HI_AT;ADD_CLAUSES] THEN
  ASM_MESON_TAC[SOURCE_HI_AT;ADD_CLAUSES;injectivity "option"]);;
let SOURCE_RECORDED_VALUE_FRAME = prove
 (`!S cval env ctx iws p outs phi values.
   source_lfpFrame S(source_recordedLfpData S cval env ctx iws p outs)phi(source_consValues values(\i. st_empty S))
    (source_lfpCarrier S(source_recordedLfpData S cval env ctx iws p outs)phi(source_consValues values(\i. st_empty S)))=
   source_recordedCarrierFrame S cval env phi ctx(\i. st_empty S)values iws p outs`,
  REWRITE_TAC[SOURCE_RECORDED_LFP_FRAME;SOURCE_RECORDED_LFP_CARRIER;SOURCE_RECORDED_CARRIER_FRAME_EXACT]);;
let SOURCE_RECORDED_NAMED_CTOR_VALUE = prove
 (`!S cval env next out ctx iws p outs cv nf m j ks closed.
   SetTheory S /\ m<LENGTH(source_ctxNames ctx) /\
   source_nthOption(source_ms_ctors(source_blockMemberAt p m))j=SOME(cv,nf) /\
   source_nthOption(source_getDefault outs m[])j=SOME(ks,closed) /\
   (!phi values. source_spineFit S cval env phi(\i. st_empty S)
      (source_lfpParams(source_recordedLfpData S cval env ctx iws p outs))values ==>
    source_spineFit S next out phi(\i. st_empty S)(source_formerParameters(source_ctxNumParams ctx)cv)values) ==>
   source_lfpCtorValue S(source_recordedLfpData S cval env ctx iws p outs)m j cv
     (source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LFP_CTOR_VALUE;LET_DEF;LET_END_DEF] THEN
  MAP_EVERY X_GEN_TAC[`phi:kname->num`;`us:klevel list`;`values:V list`;`xs:V list`;`fs:kexpr list`] THEN
  REWRITE_TAC[SOURCE_RECORDED_LFP_RAW;SOURCE_RECORDED_VALUE_FRAME] THEN STRIP_TAC THEN
  SUBGOAL_THEN `fs=source_readCtorFields(source_hiAt ctx 0)nf closed` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC SOURCE_RECORDED_VALUE_FIELDS THEN
    MAP_EVERY EXISTS_TAC[`p:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;`m:num`;`j:num`;
      `cv:constant_val`;`ks:source_nest_kind list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_INJECTION] THEN
  MATCH_MP_TAC SOURCE_NAMED_CTOR_FIT_APPLICATION THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_recorded_ctor_value_law_theorems=[
 "SOURCE_RECORDED_VALUE_FIELDS",SOURCE_RECORDED_VALUE_FIELDS;
 "SOURCE_RECORDED_VALUE_FRAME",SOURCE_RECORDED_VALUE_FRAME;
 "SOURCE_RECORDED_NAMED_CTOR_VALUE",SOURCE_RECORDED_NAMED_CTOR_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED CTOR VALUE LAW VERIFIED] %s\n%!" name)source_recorded_ctor_value_law_theorems;;
