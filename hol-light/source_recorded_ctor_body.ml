(* Constructor introduction composes the checked return reading with the
   concrete primitive LFP law; no replacement carrier or result oracle. *)
open Con_leche;;
open Source_recorded_return_value;;
let SOURCE_RECORDED_CONSTRUCTOR_BODY_MEMBER = prove
 (`!S cval env next out phi ctx rho values iws p outs m n body ty j fs xs.
   SetTheory S /\ source_retainedNames cval env next out /\ source_ctxNames ctx=source_memberNames p /\
   ALL2(ALL2(source_ctorRecordClosed(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)))
    (MAP source_ms_ctors(source_bs_members p))outs /\
   (!m j fs. m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p outs m)j=SOME fs /\
     ~(Level_eval phi(source_ctxSort ctx)=0) ==>
     source_fieldBounds S cval env phi(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)
      (Level_eval phi(source_ctxSort ctx))fs) /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p outs m)j=SOME fs /\
   source_getDefault(source_recordedResults ctx p outs m)j[]=MAP(source_readAt(source_hiAt ctx 0+n))(getAppArgs body) /\
   source_nestResHead body /\ source_returnNames env 0 body /\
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
   `outs:((source_nest_kind list#kexpr)list)list`;`m:num`;`n:num`;`body:kexpr`;`ty:kexpr`;`xs:V list`]SOURCE_RECORDED_RETURN_PRIOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_RECORDED_CONSTRUCTOR_MEMBER THEN EXISTS_TAC `fs:kexpr list` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_CTOR_FITS_AT;GSYM SOURCE_RECORDED_CARRIER_FRAME_EXACT] THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_RETURN_INDEX]);;
let source_recorded_ctor_body_theorems=["SOURCE_RECORDED_CONSTRUCTOR_BODY_MEMBER",SOURCE_RECORDED_CONSTRUCTOR_BODY_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECORDED CTOR BODY VERIFIED] %s\n%!" name)source_recorded_ctor_body_theorems;;
