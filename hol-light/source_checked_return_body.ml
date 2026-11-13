(* The successful field walk keeps the checked member return through its
   original-domain opening, while its stored fields remain normalized. *)
open Con_leche;;
open Source_checked_crest_shape;;
let SOURCE_CHECKED_CTOR_OPENED_SHAPE = prove
 (`!support c lps np ni cv nf names ds holes crest m hi vars body.
   source_ctorReturnChecked support c lps np ni cv nf /\ cv_lparams cv=lps /\
   source_boundVariables(APPEND ds holes) /\ LENGTH ds=np /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
   source_findIndex c names=SOME m /\
   source_nestCrest names(MAP LParam lps)ds holes
    (source_instantiateLevels(cv_lparams cv)(MAP LParam lps)(cv_type cv))=SOME crest /\
   source_openPisAtFvars nf crest hi=SOME(vars,body) /\ source_nestResHead body ==>
   (?ty. getAppFn body=EFVar(np+m)ty) /\ LENGTH(getAppArgs body)=ni`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(?ty. getAppFn(source_piResult crest)=EFVar(np+m)ty) /\
    LENGTH(getAppArgs(source_piResult crest))=ni` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CHECKED_CTOR_CREST_SHAPE THEN
    MAP_EVERY EXISTS_TAC[`support:kenv`;`c:kname`;`lps:kname list`;`cv:constant_val`;`nf:num`;
      `names:kname list`;`ds:kexpr list`;`holes:kexpr list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_piResult body=body` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_RES_PI_RESULT];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_OPEN_PIS_RETURN_ARITY;SOURCE_OPEN_PIS_RETURN_HEAD]);;
let SOURCE_CHECKED_NEST_CTOR_RETURN = prove
 (`!support c lps np ni ctx r env rec prog hi ds names holes cv nf cs st ks closed outs st' m.
   source_ctorReturnChecked support c lps np ni cv nf /\ cv_lparams cv=lps /\
   source_boundVariables(APPEND ds holes) /\ LENGTH ds=np /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
   source_findIndex c names=SOME m /\
   source_nestCtors ctx r env rec prog hi(MAP LParam lps)ds names holes(CONS(cv,nf)cs)st=
    INR(CONS(ks,closed)outs,st') ==>
   ?crest nds body vars ty.
    source_nestCrest names(MAP LParam lps)ds holes
     (source_instantiateLevels(cv_lparams cv)(MAP LParam lps)(cv_type cv))=SOME crest /\
    source_openPisAtFvars nf crest hi=SOME(vars,body) /\ source_nestResHead body /\
    closed=source_closeTelescope nds hi body /\ getAppFn body=EFVar(np+m)ty /\ LENGTH(getAppArgs body)=ni`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
    `rec:kexpr->source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
    `prog:source_nest_hole list`;`hi:num`;`MAP LParam lps`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
    `cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;
    `outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`]SOURCE_NEST_CTOR_OPENED_TAIL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `nds:kexpr list`(X_CHOOSE_THEN `body:kexpr`
    (X_CHOOSE_THEN `vars:kexpr list` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `(?ty. getAppFn body=EFVar(np+m)ty) /\ LENGTH(getAppArgs body)=ni`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CHECKED_CTOR_OPENED_SHAPE THEN
    MAP_EVERY EXISTS_TAC[`support:kenv`;`c:kname`;`lps:kname list`;`cv:constant_val`;`nf:num`;
      `names:kname list`;`ds:kexpr list`;`holes:kexpr list`;`crest:kexpr`;`hi:num`;`vars:kexpr list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`crest:kexpr`;`nds:kexpr list`;`body:kexpr`;`vars:kexpr list`;`ty:kexpr`] THEN ASM_REWRITE_TAC[]);;
let source_checked_return_body_theorems=[
 "SOURCE_CHECKED_CTOR_OPENED_SHAPE",SOURCE_CHECKED_CTOR_OPENED_SHAPE;
 "SOURCE_CHECKED_NEST_CTOR_RETURN",SOURCE_CHECKED_NEST_CTOR_RETURN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CHECKED RETURN BODY VERIFIED] %s\n%!" name)source_checked_return_body_theorems;;
