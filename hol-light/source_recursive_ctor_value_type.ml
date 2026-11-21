(* The actual recursive core types the original normalized constructor
   family, using the executed return-value interpretation. *)
open Con_leche;;
open Source_ctor_value_type;;
open Source_recursive_ctor_introduction;;
let SOURCE_RECURSIVE_CONSTRUCTOR_VALUE_BODY = prove
 (`!S cval env next out phi ctx rho values iws p outs m n body ty j fs xs.
   SetTheory S /\ source_retainedNames cval env next out /\ source_ctxNames ctx=source_memberNames p /\
   source_lfpCore S(source_recordedLfpData S cval env ctx iws p outs) /\
   source_lfpParamSat S(source_recordedLfpData S cval env ctx iws p outs)phi(source_consValues values rho) /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p outs m)j=SOME fs /\
   source_getDefault(source_recordedResults ctx p outs m)j[]=MAP(source_readAt(source_hiAt ctx 0+n))(getAppArgs body) /\
   source_nestResHead body /\ ALL(source_valueResolved env)(MAP(source_readAt(source_hiAt ctx 0+n))(getAppArgs body)) /\
   getAppFn body=EFVar(source_ctxNumParams ctx+m)ty /\ LENGTH xs=n /\
   LENGTH(getAppArgs body)=LENGTH(source_contextIndices ctx m) /\
   source_spineFit S cval env phi(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)fs xs /\
   source_gradedTy S next out phi
    (source_consValues xs(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs))
    (source_readAt(source_hiAt ctx 0+n)body) ==>
   st_mem S(source_injection S(Level_eval phi(source_ctxSort ctx))j xs)
    (interp S next out(source_readAt(source_hiAt ctx 0+n)body)phi
     (source_consValues xs(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`next:kname->(kname->num)->V`;`out:kenv`;
   `phi:kname->num`;`ctx:source_nest_ctx`;`rho:num->V`;`values:V list`;`iws:(kname->num)->num->num`;`p:source_block_shape`;
   `outs:((source_nest_kind list#kexpr)list)list`;`m:num`;`n:num`;`body:kexpr`;`ty:kexpr`;`xs:V list`]SOURCE_RECORDED_RETURN_VALUE_PRIOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_RECURSIVE_RECORDED_CONSTRUCTOR_MEMBER THEN EXISTS_TAC `fs:kexpr list` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_CTOR_FITS_AT;GSYM SOURCE_RECORDED_CARRIER_FRAME_EXACT] THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_RETURN_INDEX]);;
let SOURCE_RECURSIVE_CONSTRUCTOR_VALUE_TYPE = prove
 (`!S cval env next out phi ctx rho values iws p outs m n body ty j fs.
   SetTheory S /\ source_retainedNames cval env next out /\ source_ctxNames ctx=source_memberNames p /\
   source_lfpCore S(source_recordedLfpData S cval env ctx iws p outs) /\
   source_lfpParamSat S(source_recordedLfpData S cval env ctx iws p outs)phi(source_consValues values rho) /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p outs m)j=SOME fs /\
   source_getDefault(source_recordedResults ctx p outs m)j[]=MAP(source_readAt(source_hiAt ctx 0+n))(getAppArgs body) /\
   source_nestResHead body /\ ALL(source_valueResolved env)(MAP(source_readAt(source_hiAt ctx 0+n))(getAppArgs body)) /\
   getAppFn body=EFVar(source_ctxNumParams ctx+m)ty /\ LENGTH fs=n /\
   LENGTH(getAppArgs body)=LENGTH(source_contextIndices ctx m) /\ ALL(source_constsResolve env)fs /\
   source_gradedTy S next out phi(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)
    (source_mkPis fs(source_readAt(source_hiAt ctx 0+n)body)) ==>
   st_mem S(source_holeFamily S cval env phi
     (source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)fs
     (\xs. source_injection S(Level_eval phi(source_ctxSort ctx))j xs))
    (interp S next out(source_mkPis fs(source_readAt(source_hiAt ctx 0+n)body))phi
     (source_recordedCarrierFrame S cval env phi ctx rho values iws p outs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_RETAINED_HOLE_FAMILY_TYPE_MEMBER THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_GRADEDTY];ALL_TAC] THEN
  X_GEN_TAC `xs:V list` THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_RECURSIVE_CONSTRUCTOR_VALUE_BODY THEN
  MAP_EVERY EXISTS_TAC[`m:num`;`ty:kexpr`;`fs:kexpr list`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH];
    MATCH_MP_TAC SOURCE_GRADED_TELESCOPE_TAIL THEN EXISTS_TAC `fs:kexpr list` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_RESOLVED_SPINE_FIT]]);;
let source_recursive_ctor_value_type_theorems=[
 "SOURCE_RECURSIVE_CONSTRUCTOR_VALUE_BODY",SOURCE_RECURSIVE_CONSTRUCTOR_VALUE_BODY;
 "SOURCE_RECURSIVE_CONSTRUCTOR_VALUE_TYPE",SOURCE_RECURSIVE_CONSTRUCTOR_VALUE_TYPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSIVE CTOR VALUE TYPE VERIFIED] %s\n%!" name)source_recursive_ctor_value_type_theorems;;
