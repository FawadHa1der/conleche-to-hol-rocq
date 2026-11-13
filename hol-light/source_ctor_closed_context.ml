(* Stored normalized constructor telescopes retain their actual satisfying
   annotation context, including all erased annotations. *)
open Con_leche;;
open Source_recorded_field_bounds;;
let SOURCE_CONTEXTUAL_CTOR_CLOSED_CONTEXT = prove
 (`!S cval phi ctx r env fuel prog hi us ds names holes cv nf cs st ks closed outs st' rho.
   SetTheory S /\ source_callsSound S cval env phi r /\
   LENGTH names=LENGTH holes /\ hi=LENGTH(APPEND ds holes) /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\ source_boundVariables(APPEND ds holes) /\
   GSat S cval env(source_variableContext(APPEND ds holes))phi rho /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS(cv,nf)cs)st=
     INR(CONS(ks,closed)outs,st') ==>
   source_framedTypeAt S cval env phi rho hi closed`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
   `fuel:kexpr->num`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
   `cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;
   `outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`;`rho:num->V`] SOURCE_CONTEXTUAL_CTOR_READING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `nds:kexpr list`
    (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `next:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi rho hi crest` ASSUME_TAC THENL
   [
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;
   `\crest. source_nestPos r env ctx((fuel:kexpr->num)crest)`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;
   `ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;
   `(CONS(ks:source_nest_kind list,closed:kexpr)(outs:(source_nest_kind list#kexpr)list),st':source_nest_state)`;
   `crest:kexpr`;`rho:num->V`] SOURCE_ACCEPTED_CREST_TYPE) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`nf:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `ctx:source_nest_ctx`;`(fuel:kexpr->num)crest`;`prog:source_nest_hole list`;`hi:num`;`0`;`crest:kexpr`;`st:source_nest_state`;
    `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`next:source_nest_state`;`rho:num->V`]SOURCE_NORMAL_CLOSED_CONTEXT) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_MESON_TAC[]);;
let SOURCE_CONTEXTUAL_CTORS_CLOSED_CONTEXT = prove
 (`!cs ctx r env fuel prog hi us ds names holes st outs st' S cval phi rho.
   SetTheory S /\ source_callsSound S cval env phi r /\ LENGTH names=LENGTH holes /\ hi=LENGTH(APPEND ds holes) /\
   (!c. MEM c cs ==> source_fvarRange(cv_type(FST c))=0 /\ source_bvarBound(cv_type(FST c))=0) /\
   source_boundVariables(APPEND ds holes) /\ GSat S cval env(source_variableContext(APPEND ds holes))phi rho /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes cs st=INR(outs,st') ==>
   ALL2(\c q. source_framedTypeAt S cval env phi rho hi(SND q))cs outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO_MEMBER THEN
  EXISTS_TAC `\c:constant_val#num. \q:source_nest_kind list#kexpr. ?rest s qs s'.
    source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS c rest)s=INR(CONS q qs,s')` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_CTORS_CALLS THEN MAP_EVERY EXISTS_TAC[`st:source_nest_state`;`st':source_nest_state`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC[`c:constant_val#num`;`q:source_nest_kind list#kexpr`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `rest:(constant_val#num)list`
      (X_CHOOSE_THEN `s:source_nest_state`(X_CHOOSE_THEN `qs:(source_nest_kind list#kexpr)list`
        (X_CHOOSE_THEN `s':source_nest_state` ASSUME_TAC))))) THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
      `fuel:kexpr->num`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
      `FST(c:constant_val#num)`;`SND(c:constant_val#num)`;`rest:(constant_val#num)list`;`s:source_nest_state`;
      `FST(q:source_nest_kind list#kexpr)`;`SND(q:source_nest_kind list#kexpr)`;`qs:(source_nest_kind list#kexpr)list`;
      `s':source_nest_state`;`rho:num->V`]SOURCE_CONTEXTUAL_CTOR_CLOSED_CONTEXT) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;
let SOURCE_CONTEXTUAL_ROOT_CLOSED_CONTEXT = prove
 (`!css r env ctx holes st outs st' S cval phi rho.
   SetTheory S /\ source_callsSound S cval env phi r /\ LENGTH(source_ctxNames ctx)=LENGTH holes /\
   source_hiAt ctx 0=LENGTH(APPEND(source_ctxParams ctx)holes) /\
   (!cs c. MEM cs css /\ MEM c cs ==> source_fvarRange(cv_type(FST c))=0 /\ source_bvarBound(cv_type(FST c))=0) /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   GSat S cval env(source_variableContext(APPEND(source_ctxParams ctx)holes))phi rho /\
   source_nestRoot r env ctx holes css st=INR(outs,st') ==>
   ALL2(ALL2(\c q. source_framedTypeAt S cval env phi rho(source_hiAt ctx 0)(SND q)))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO_MEMBER THEN
  EXISTS_TAC `\cs:(constant_val#num)list. \os:(source_nest_kind list#kexpr)list. ?s s'.
    source_nestCtors ctx r env(\crest. source_nestPos r env ctx(source_whnfWalkFuel crest))[]
      (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs s=INR(os,s')` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_ROOT_CALLS THEN MAP_EVERY EXISTS_TAC[`st:source_nest_state`;`st':source_nest_state`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC[`cs:(constant_val#num)list`;`os:(source_nest_kind list#kexpr)list`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `s:source_nest_state`(X_CHOOSE_THEN `s':source_nest_state` ASSUME_TAC))) THEN
    MATCH_MP_TAC SOURCE_CONTEXTUAL_CTORS_CLOSED_CONTEXT THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`r:source_calls`;`source_whnfWalkFuel`;`[]:source_nest_hole list`;`MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;`source_ctxNames ctx`;`holes:kexpr list`;`s:source_nest_state`;`s':source_nest_state`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let source_ctor_closed_context_theorems=[
 "SOURCE_CONTEXTUAL_CTOR_CLOSED_CONTEXT",SOURCE_CONTEXTUAL_CTOR_CLOSED_CONTEXT;
 "SOURCE_CONTEXTUAL_CTORS_CLOSED_CONTEXT",SOURCE_CONTEXTUAL_CTORS_CLOSED_CONTEXT;
 "SOURCE_CONTEXTUAL_ROOT_CLOSED_CONTEXT",SOURCE_CONTEXTUAL_ROOT_CLOSED_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR CLOSED CONTEXT VERIFIED] %s\n%!" name)source_ctor_closed_context_theorems;;
