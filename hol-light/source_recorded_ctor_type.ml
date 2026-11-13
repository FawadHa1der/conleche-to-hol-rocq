(* Curry the original normalized field values into the checked constructor
   telescope. Both return membership and dependent domains are derived. *)
open Con_leche;;
open Source_recorded_ctor_body;;
open Source_retained_ctor_values;;
let SOURCE_RECORDED_CONSTRUCTOR_TYPE = prove
 (`!S cval env next out phi ctx rho values iws p outs m n body ty j fs.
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
  MATCH_MP_TAC SOURCE_RECORDED_CONSTRUCTOR_BODY_MEMBER THEN
  MAP_EVERY EXISTS_TAC[`m:num`;`ty:kexpr`;`fs:kexpr list`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH];
    MATCH_MP_TAC SOURCE_GRADED_TELESCOPE_TAIL THEN EXISTS_TAC `fs:kexpr list` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_RESOLVED_SPINE_FIT]]);;
let source_recorded_ctor_type_theorems=["SOURCE_RECORDED_CONSTRUCTOR_TYPE",SOURCE_RECORDED_CONSTRUCTOR_TYPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECORDED CTOR TYPE VERIFIED] %s\n%!" name)source_recorded_ctor_type_theorems;;
