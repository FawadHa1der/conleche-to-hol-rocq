(* Constructor normalization now consumes its actual context bindings and
   recorded inference/sort calls; no separate crest-type premise remains. *)
open Con_leche;;
open Source_ctor_reading;;
open Source_crest_checked;;
let SOURCE_CONTEXTUAL_CTOR_READING = prove
 (`!S cval phi ctx r env fuel prog hi us ds names holes cv nf cs st ks closed outs st' rho.
   SetTheory S /\ source_callsSound S cval env phi r /\
   LENGTH names=LENGTH holes /\ hi=LENGTH(APPEND ds holes) /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\ source_boundVariables(APPEND ds holes) /\
   GSat S cval env(source_variableContext(APPEND ds holes))phi rho /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS(cv,nf)cs)st=
     INR(CONS(ks,closed)outs,st') ==>
   ?crest nds body next.
    source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
    source_nestFields(source_nestPos r env ctx(fuel crest))prog hi nf 0 crest st=INR(ks,(nds,(body,next))) /\
    LENGTH nds=nf /\ closed=source_closeTelescope nds hi body /\ source_frame hi closed /\
    source_gradedTy S cval env phi rho(source_readAt hi closed) /\
    interp S cval env(source_readAt hi crest)phi rho=interp S cval env(source_readAt hi closed)phi rho /\
    source_goodFields S cval env phi rho(source_readFields hi nds) /\
    (!xs. source_spineFit S cval env phi rho(source_readFields hi nds)xs ==>
      source_framedTypeAt S cval env phi(source_consValues xs rho)(hi+nf)body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
   `fuel:kexpr->num`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
   `cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;
   `outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`;`rho:num->V`] SOURCE_ACCEPTED_CTOR_READING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `crest:kexpr` THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;
   `\crest. source_nestPos r env ctx((fuel:kexpr->num)crest)`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;
   `ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;
   `(CONS(ks:source_nest_kind list,closed:kexpr)(outs:(source_nest_kind list#kexpr)list),st':source_nest_state)`;
   `crest:kexpr`;`rho:num->V`] SOURCE_ACCEPTED_CREST_TYPE) THEN ASM_REWRITE_TAC[]);;
let source_contextual_ctor_theorems = ["SOURCE_CONTEXTUAL_CTOR_READING",SOURCE_CONTEXTUAL_CTOR_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CONTEXTUAL CTOR VERIFIED] %s\n%!" name)source_contextual_ctor_theorems;;
