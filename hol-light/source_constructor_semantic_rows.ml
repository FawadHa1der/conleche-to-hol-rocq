(* Actual constructor normalization records carry their graded readings
   and dependent field domains in the same satisfying source context. *)
open Con_leche;;
open Source_constructor_run_rows;;
let SOURCE_CTOR_RECORD_SEMANTIC = new_definition
 `source_ctorRecordSemantic S cval env phi rho hi us ds names holes(c:constant_val#num)(q:source_nest_kind list#kexpr) <=>
   ?crest nds body.
    source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams(FST c))us(cv_type(FST c)))=SOME crest /\
    LENGTH nds=SND c /\ SND q=source_closeTelescope nds hi body /\ source_frame hi(SND q) /\
    source_readAt hi(SND q)=source_mkPis(source_readFields hi nds)(source_readAt(hi+SND c)body) /\
    source_gradedTy S cval env phi rho(source_readAt hi(SND q)) /\
    interp S cval env(source_readAt hi crest)phi rho=interp S cval env(source_readAt hi(SND q))phi rho /\
    source_goodFields S cval env phi rho(source_readFields hi nds) /\
    (!xs. source_spineFit S cval env phi rho(source_readFields hi nds)xs ==>
     source_framedTypeAt S cval env phi(source_consValues xs rho)(hi+SND c)body)`;;
let SOURCE_ALL2_MONO_MEMBER = prove
 (`!xs:A list. !ys:B list. !P Q.
   ALL2 P xs ys /\ (!x y. MEM x xs /\ P x y ==> Q x y) ==> ALL2 Q xs ys`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:B list`(cases "list")) THEN
  REWRITE_TAC[ALL2;MEM] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[];FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `P:A->B->bool` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let SOURCE_CONTEXTUAL_CTOR_SEMANTIC = prove
 (`!S cval phi ctx r env fuel prog hi us ds names holes cv nf cs st ks closed outs st' rho.
   SetTheory S /\ source_callsSound S cval env phi r /\ LENGTH names=LENGTH holes /\ hi=LENGTH(APPEND ds holes) /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\ source_boundVariables(APPEND ds holes) /\
   GSat S cval env(source_variableContext(APPEND ds holes))phi rho /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS(cv,nf)cs)st=
     INR(CONS(ks,closed)outs,st') ==>
   source_ctorRecordSemantic S cval env phi rho hi us ds names holes(cv,nf)(ks,closed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
    `fuel:kexpr->num`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
    `cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;
    `outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`;`rho:num->V`]SOURCE_CONTEXTUAL_CTOR_READING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `nds:kexpr list`
    (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `next:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_frame hi crest` ASSUME_TAC THENL
   [MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;
      `source_instantiateLevels(cv_lparams cv)us(cv_type cv)`;`crest:kexpr`]SOURCE_CREST_FRAME) THEN
    ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND;LE_0];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawFieldFrames hi nds /\ source_frame(hi+nf)body` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`nf:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`(fuel:kexpr->num)crest`;
      `prog:source_nest_hole list`;`hi:num`;`0`;`crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;
      `nds:kexpr list`;`body:kexpr`;`next:source_nest_state`]SOURCE_NEST_FIELDS_FRAMES) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_MESON_TAC[SOURCE_CALLS_WHNF_FRAMES];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CTOR_RECORD_SEMANTIC;FST;SND] THEN MAP_EVERY EXISTS_TAC[`crest:kexpr`;`nds:kexpr list`;`body:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(SPECL[`nds:kexpr list`;`hi:num`;`body:kexpr`]SOURCE_READ_CLOSE_TELESCOPE) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_CONTEXTUAL_CTORS_SEMANTIC = prove
 (`!cs ctx r env fuel prog hi us ds names holes st outs st' S cval phi rho.
   SetTheory S /\ source_callsSound S cval env phi r /\ LENGTH names=LENGTH holes /\ hi=LENGTH(APPEND ds holes) /\
   (!c. MEM c cs ==> source_fvarRange(cv_type(FST c))=0 /\ source_bvarBound(cv_type(FST c))=0) /\
   source_boundVariables(APPEND ds holes) /\ GSat S cval env(source_variableContext(APPEND ds holes))phi rho /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes cs st=INR(outs,st') ==>
   ALL2(source_ctorRecordSemantic S cval env phi rho hi us ds names holes)cs outs`,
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
      `s':source_nest_state`;`rho:num->V`]SOURCE_CONTEXTUAL_CTOR_SEMANTIC) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;
let SOURCE_CONTEXTUAL_ROOT_SEMANTIC = prove
 (`!css r env ctx holes st outs st' S cval phi rho.
   SetTheory S /\ source_callsSound S cval env phi r /\ LENGTH(source_ctxNames ctx)=LENGTH holes /\
   source_hiAt ctx 0=LENGTH(APPEND(source_ctxParams ctx)holes) /\
   (!cs c. MEM cs css /\ MEM c cs ==> source_fvarRange(cv_type(FST c))=0 /\ source_bvarBound(cv_type(FST c))=0) /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   GSat S cval env(source_variableContext(APPEND(source_ctxParams ctx)holes))phi rho /\
   source_nestRoot r env ctx holes css st=INR(outs,st') ==>
   ALL2(ALL2(source_ctorRecordSemantic S cval env phi rho(source_hiAt ctx 0)
     (MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO_MEMBER THEN
  EXISTS_TAC `\cs:(constant_val#num)list. \os:(source_nest_kind list#kexpr)list. ?s s'.
    source_nestCtors ctx r env(\crest. source_nestPos r env ctx(source_whnfWalkFuel crest))[]
      (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs s=INR(os,s')` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_ROOT_CALLS THEN MAP_EVERY EXISTS_TAC[`st:source_nest_state`;`st':source_nest_state`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC[`cs:(constant_val#num)list`;`os:(source_nest_kind list#kexpr)list`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `s:source_nest_state`(X_CHOOSE_THEN `s':source_nest_state` ASSUME_TAC))) THEN
    MATCH_MP_TAC SOURCE_CONTEXTUAL_CTORS_SEMANTIC THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`r:source_calls`;`source_whnfWalkFuel`;`[]:source_nest_hole list`;`s:source_nest_state`;`s':source_nest_state`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let SOURCE_CTOR_SEMANTIC_FIELDS = prove
 (`!S cval env phi rho hi us ds names holes c q.
   source_ctorRecordSemantic S cval env phi rho hi us ds names holes c q ==>
   source_gradedTy S cval env phi rho(source_readAt hi(SND q)) /\
   source_goodFields S cval env phi rho(source_readCtorFields hi(SND c)(SND q))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTOR_RECORD_SEMANTIC] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `nds:kexpr list`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`hi:num`;`SND(c:constant_val#num)`;`SND(q:source_nest_kind list#kexpr)`;
    `source_readFields hi nds`;`source_readAt(hi+SND(c:constant_val#num))body`]SOURCE_READ_CTOR_EXACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH];STRIP_TAC THEN ASM_REWRITE_TAC[]]);;
let source_constructor_semantic_rows_theorems=[
 "SOURCE_CTOR_SEMANTIC_FIELDS",SOURCE_CTOR_SEMANTIC_FIELDS;
 "SOURCE_ALL2_MONO_MEMBER",SOURCE_ALL2_MONO_MEMBER;
 "SOURCE_CONTEXTUAL_CTOR_SEMANTIC",SOURCE_CONTEXTUAL_CTOR_SEMANTIC;
 "SOURCE_CONTEXTUAL_CTORS_SEMANTIC",SOURCE_CONTEXTUAL_CTORS_SEMANTIC;
 "SOURCE_CONTEXTUAL_ROOT_SEMANTIC",SOURCE_CONTEXTUAL_ROOT_SEMANTIC];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CONSTRUCTOR SEMANTIC ROWS VERIFIED] %s\n%!" name)source_constructor_semantic_rows_theorems;;
