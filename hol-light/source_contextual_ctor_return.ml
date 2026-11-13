(* The actual constructor call supplies one normalized telescope together
   with its graded semantics, exact member return, and prior index support. *)
open Con_leche;;
open Source_ctor_body_guards;;
open Source_return_reading;;
let SOURCE_CONTEXTUAL_CTOR_RETURN_READING = prove
 (`!S cval phi ctx r env fuel prog hi ds names holes cv nf cs st ks closed outs st' rho support c lps np ni m.
   SetTheory S /\ source_callsSound S cval env phi r /\
   LENGTH names=LENGTH holes /\ hi=LENGTH(APPEND ds holes) /\ LENGTH ds=np /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\ source_boundVariables(APPEND ds holes) /\
   GSat S cval env(source_variableContext(APPEND ds holes))phi rho /\
   source_ctorReturnChecked support c lps np ni cv nf /\ cv_lparams cv=lps /\ source_findIndex c names=SOME m /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi(MAP LParam lps)ds names holes(CONS(cv,nf)cs)st=
     INR(CONS(ks,closed)outs,st') ==>
   ?crest nds body ty.
    source_nestCrest names(MAP LParam lps)ds holes(source_instantiateLevels(cv_lparams cv)(MAP LParam lps)(cv_type cv))=SOME crest /\
    LENGTH nds=nf /\ closed=source_closeTelescope nds hi body /\ source_frame hi closed /\
    source_readAt hi closed=source_mkPis(source_readFields hi nds)(source_readAt(hi+nf)body) /\
    source_gradedTy S cval env phi rho(source_readAt hi closed) /\
    interp S cval env(source_readAt hi crest)phi rho=interp S cval env(source_readAt hi closed)phi rho /\
    source_goodFields S cval env phi rho(source_readFields hi nds) /\
    source_nestResHead body /\ getAppFn body=EFVar(np+m)ty /\ LENGTH(getAppArgs body)=ni /\
    ALL(source_constsResolve support)(MAP(source_readAt(hi+nf))(getAppArgs body)) /\
    (!xs. source_spineFit S cval env phi rho(source_readFields hi nds)xs ==>
      source_framedTypeAt S cval env phi(source_consValues xs rho)(hi+nf)body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
    `fuel:kexpr->num`;`prog:source_nest_hole list`;`hi:num`;`MAP LParam lps`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
    `cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;
    `outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`;`rho:num->V`]SOURCE_CONTEXTUAL_CTOR_READING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `nds:kexpr list`
    (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `next:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_nestResHead body` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
      `\crest. source_nestPos r env ctx((fuel:kexpr->num)crest)`;`prog:source_nest_hole list`;`hi:num`;
      `MAP LParam lps`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;
      `cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;
      `outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`;`crest:kexpr`;`nds:kexpr list`;`body:kexpr`;`next:source_nest_state`]
      SOURCE_NEST_CTOR_BODY_GUARDS) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?vars. source_openPisAtFvars nf crest hi=SOME(vars,body)`
    (X_CHOOSE_TAC `vars:kexpr list`) THENL
   [ASM_MESON_TAC[SOURCE_NEST_FIELDS_OPENED_TAIL;ADD_CLAUSES];ALL_TAC] THEN
  SUBGOAL_THEN `(?ty. getAppFn body=EFVar(np+m)ty) /\ LENGTH(getAppArgs body)=ni` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CHECKED_CTOR_OPENED_SHAPE THEN
    MAP_EVERY EXISTS_TAC[`support:kenv`;`c:kname`;`lps:kname list`;`cv:constant_val`;`nf:num`;`names:kname list`;
      `ds:kexpr list`;`holes:kexpr list`;`crest:kexpr`;`hi:num`;`vars:kexpr list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_returnNames support 0 body` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CHECKED_CTOR_OPENED_NAMES THEN
    MAP_EVERY EXISTS_TAC[`c:kname`;`lps:kname list`;`np:num`;`ni:num`;`cv:constant_val`;`nf:num`;`names:kname list`;
      `ds:kexpr list`;`holes:kexpr list`;`crest:kexpr`;`m:num`;`hi:num`;`vars:kexpr list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame hi crest` ASSUME_TAC THENL
   [MP_TAC(SPECL[`names:kname list`;`MAP LParam lps`;`ds:kexpr list`;`holes:kexpr list`;
      `source_instantiateLevels(cv_lparams cv)(MAP LParam lps)(cv_type cv)`;`crest:kexpr`]SOURCE_CREST_FRAME) THEN
    ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND;LE_0];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawFieldFrames hi nds /\ source_frame(hi+nf)body` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`nf:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`(fuel:kexpr->num)crest`;
      `prog:source_nest_hole list`;`hi:num`;`0`;`crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;
      `nds:kexpr list`;`body:kexpr`;`next:source_nest_state`]SOURCE_NEST_FIELDS_FRAMES) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[SOURCE_CALLS_WHNF_FRAMES];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`crest:kexpr`;`nds:kexpr list`;`body:kexpr`;`ty:kexpr`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL[`nds:kexpr list`;`hi:num`;`body:kexpr`]SOURCE_READ_CLOSE_TELESCOPE) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_RETURN_NAMES_READING THEN ASM_REWRITE_TAC[]]);;
let source_contextual_ctor_return_theorems=["SOURCE_CONTEXTUAL_CTOR_RETURN_READING",SOURCE_CONTEXTUAL_CTOR_RETURN_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CONTEXTUAL CTOR RETURN VERIFIED] %s\n%!" name)source_contextual_ctor_return_theorems;;
