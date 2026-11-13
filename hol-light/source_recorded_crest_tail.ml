(* The declared-parameter fixed valuation identifies the exact instantiated
   crest with the original raw constructor parameter tail. *)
open Con_leche;;
open Source_projected_crest_reading;;
open Source_recorded_ctor_assignment;;
let SOURCE_RECORDED_CREST_RAW_TAIL = prove
 (`!S cval env r p isRec out cvs p1 ctx hs first iws outs phi values cv crest vars tail fs rest.
   SetTheory S /\ source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_nthOption cvs 0=SOME first /\ source_callsSound S cval env phi r /\
   Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx))=phi /\
   source_spineFit S cval env phi(\i. st_empty S)(source_formerParameters(source_bs_nP p)first)values /\
   source_boundVariables(APPEND(source_ctxParams ctx)hs) /\ source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
   cv_lparams cv=source_ctxLps ctx /\
   source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)hs
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv))=SOME crest /\
   source_openPisAtFvars(source_ctxNumParams ctx)(cv_type cv)0=SOME(vars,tail) /\
   source_stripPis(source_ctxNumParams ctx)(cv_type cv)=SOME(fs,rest) ==>
   interp S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out(source_readAt(source_hiAt ctx 0)crest)phi
    (source_recordedCarrierFrame S cval env phi ctx(\i. st_empty S)values iws p1 outs)=
   interp S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out rest phi(source_consValues values(\i. st_empty S))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`p:source_block_shape`;
   `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
   `first:constant_val`;`iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`;
   `phi:kname->num`;`values:V list`;`cv_type cv`;`crest:kexpr`;`vars:kexpr list`;`tail:kexpr`;`fs:kexpr list`;`rest:kexpr`]
    SOURCE_ACCEPTED_PROJECTED_CREST_READING) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)hs
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv))=SOME crest` THEN
  ASM_REWRITE_TAC[SOURCE_INSTANTIATE_SELF]);;
let SOURCE_RECORDED_CTOR_TAIL_MEMBER = prove
 (`!S cval env r p isRec out cvs p1 ctx hs first iws outs phi values cv nf j closed crest vars tail fs rest.
   SetTheory S /\ source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_nthOption cvs 0=SOME first /\ source_callsSound S cval env phi r /\
   Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx))=phi /\
   source_spineFit S cval env phi(\i. st_empty S)(source_formerParameters(source_bs_nP p)first)values /\
   source_boundVariables(APPEND(source_ctxParams ctx)hs) /\ source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
   cv_lparams cv=source_ctxLps ctx /\
   source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)hs
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv))=SOME crest /\
   source_openPisAtFvars(source_ctxNumParams ctx)(cv_type cv)0=SOME(vars,tail) /\
   source_stripPis(source_ctxNumParams ctx)(cv_type cv)=SOME(fs,rest) /\
   st_mem S(source_recordedCtorAt S cval env phi ctx(\i. st_empty S)values iws p1 outs j nf closed)
     (interp S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out(source_readAt(source_hiAt ctx 0)crest)phi
      (source_recordedCarrierFrame S cval env phi ctx(\i. st_empty S)values iws p1 outs)) ==>
   st_mem S(source_recordedCtorAt S cval env phi ctx(\i. st_empty S)values iws p1 outs j nf closed)
    (interp S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out rest phi(source_consValues values(\i. st_empty S)))`,
  MESON_TAC[SOURCE_RECORDED_CREST_RAW_TAIL]);;
let source_recorded_crest_tail_theorems=[
 "SOURCE_RECORDED_CREST_RAW_TAIL",SOURCE_RECORDED_CREST_RAW_TAIL;
 "SOURCE_RECORDED_CTOR_TAIL_MEMBER",SOURCE_RECORDED_CTOR_TAIL_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECORDED CREST TAIL VERIFIED] %s\n%!" name)source_recorded_crest_tail_theorems;;
