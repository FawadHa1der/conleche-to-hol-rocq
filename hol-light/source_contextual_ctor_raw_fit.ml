(* An executed constructor's retained normalized fields fit exactly the
   raw parameter-specialized telescope in the same model. Hole values are
   removed using source scope, never by semantic Pi-value inversion. *)
open Con_leche;;
open Source_ctor_field_equality;;
open Source_crest_field_fit;;
open Source_ctor_opened_tail;;
open Source_nest_frames;;
let SOURCE_CONTEXTUAL_CTOR_RAW_FIT = prove
 (`!S cval phi ctx r env fuel prog hi us ds names holes cv nf cs st ks closed outs st' rho extra opened fs rest xs.
   SetTheory S /\ source_callsSound S cval env phi r /\
   LENGTH names=LENGTH holes /\ hi=LENGTH(APPEND ds holes) /\ LENGTH extra=LENGTH holes /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\ source_boundVariables(APPEND ds holes) /\
   GSat S cval env(source_variableContext(APPEND ds holes))phi(source_consValues extra rho) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS(cv,nf)cs)st=
     INR(CONS(ks,closed)outs,st') /\
   source_instPisWith(source_nestPhs(LENGTH ds))(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME opened /\
   source_stripPis nf opened=SOME(fs,rest) /\
   (!c m. source_findIndex c names=SOME m ==>
    spine_apps S(interp S cval env(EConst c us)phi(source_consValues extra rho))
     (list_of_seq(\i. source_consValues extra rho(hi-1-i))(LENGTH ds))=
      source_consValues extra rho(hi-1-(LENGTH ds+m))) ==>
   (source_spineFit S cval env phi(source_consValues extra rho)(source_readCtorFields hi nf closed)xs <=>
    source_spineFit S cval env phi rho(source_readCtorFields(LENGTH ds)nf opened)xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`ctx:source_nest_ctx`;`r:source_calls`;
   `env:kenv`;`fuel:kexpr->num`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;
   `holes:kexpr list`;`cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;
   `closed:kexpr`;`outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`;`source_consValues(extra:V list)(rho:num->V)`]
   SOURCE_CONTEXTUAL_CTOR_FIELD_EQUALITY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?fvs body. source_openPisAtFvars nf crest hi=SOME(fvs,body)`
   (X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `body:kexpr` ASSUME_TAC)) THENL
   [MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
     `\crest. source_nestPos r env ctx((fuel:kexpr->num)crest)`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;
     `ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;
     `st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;`outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`]
     SOURCE_NEST_CTOR_OPENED_TAIL) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame hi crest` ASSUME_TAC THENL
   [MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;
     `source_instantiateLevels(cv_lparams cv)us(cv_type cv)`;`crest:kexpr`]SOURCE_CREST_FRAME) THEN
    ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND;LE_0] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_fieldsEqual S cval env phi(source_consValues extra rho)
    (source_readCtorFields hi nf closed)(source_readCtorFields hi nf crest)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`nf:num`;`crest:kexpr`;`hi:num`;`fvs:kexpr list`;`body:kexpr`]SOURCE_OPENED_CTOR_FIELDS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`fvs:kexpr list`;`body:kexpr`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `source_openPisAtFvars nf crest hi=SOME(fvs,body)` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;
   `source_instantiateLevels(cv_lparams cv)us(cv_type cv)`;`crest:kexpr`;`opened:kexpr`;`nf:num`;`fs:kexpr list`;`rest:kexpr`;
   `extra:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]
    SOURCE_CREST_RAW_FIELD_FIT) THEN
  ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `!c m. source_findIndex c names=SOME m ==>
     spine_apps S(interp S cval env(EConst c us)phi(source_consValues extra rho))
      (list_of_seq(\i. source_consValues extra rho(hi-1-i))(LENGTH(ds:kexpr list)))=
       source_consValues extra rho(hi-1-(LENGTH(ds:kexpr list)+m))` THEN ASM_REWRITE_TAC[LENGTH_APPEND];ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL[`source_readCtorFields hi nf closed`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
   `phi:kname->num`;`source_consValues(extra:V list)(rho:num->V)`;`source_readCtorFields hi nf crest`]SOURCE_FIELDS_EQUAL_SPINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `xs:V list`) THEN ASM_REWRITE_TAC[LENGTH_APPEND]);;
let source_contextual_ctor_raw_fit_theorems=["SOURCE_CONTEXTUAL_CTOR_RAW_FIT",SOURCE_CONTEXTUAL_CTOR_RAW_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTEXTUAL CTOR RAW FIT VERIFIED] %s\n%!" name)source_contextual_ctor_raw_fit_theorems;;
